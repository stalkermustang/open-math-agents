import EightVortex.Geometry
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! Pair cancellation and removal of translation and scale in the physical equations. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace EightVortex

theorem force_reciprocal (z : Positions) (i : Label) :
    force z i = ∑ j, (conj (z i - z j))⁻¹ := by
  unfold force
  have reciprocal (x : ℂ) : x / (Complex.normSq x : ℂ) = (conj x)⁻¹ := by
    rw [Complex.inv_def]
    simp [div_eq_mul_inv]
  simp_rw [reciprocal]
  simp

/-- Every unordered pair contributes precisely one to the complex moment of the force. -/
theorem virial (z : Positions) (hz : Function.Injective z) (c : ℂ) :
    ∑ i, conj (z i - c) * force z i = 28 := by
  classical
  let p (i j : Label) := conj (z i-c) * (conj (z i-z j))⁻¹
  have pair (i j : Label) : p i j + p j i = 1 - (if j = i then 1 else 0) := by
    by_cases h : j = i
    · subst j
      simp [p]
    · have hn : conj (z i) - conj (z j) ≠ 0 := sub_ne_zero.mpr <| by
        intro eq
        exact h (hz (by simpa using congrArg (starRingEnd ℂ) eq)).symm
      simp only [p, map_sub, if_neg h, sub_zero]
      rw [show conj (z j) - conj (z i) = -(conj (z i) - conj (z j)) by ring, inv_neg]
      field_simp
      ring
  have swap : (∑ i, ∑ j, p j i) = ∑ i, ∑ j, p i j := Finset.sum_comm
  have total : (∑ i, ∑ j, p i j) + (∑ i, ∑ j, p j i) = 56 := by
    simp_rw [← Finset.sum_add_distrib, pair, Finset.sum_sub_distrib]
    norm_num
  rw [swap] at total
  simp_rw [force_reciprocal, Finset.mul_sum]
  change (∑ i, ∑ j, p i j) = 28
  linear_combination (1 / 2 : ℂ) * total

def inertia (z : Positions) : ℝ := ∑ i, Complex.normSq (z i - centre z)

theorem rate_mul_inertia {z : Positions} (hz : Function.Injective z) {rate : ℝ}
    (h : Balances z rate) : rate * inertia z = 28 := by
  have hv := virial z hz (centre z)
  unfold Balances at h
  simp_rw [h] at hv
  apply Complex.ofReal_injective
  push_cast
  simp only [inertia, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Finset.mul_sum]
  convert hv using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem rate_pos {z : Positions} (hz : Function.Injective z) {rate : ℝ}
    (h : Balances z rate) : 0 < rate := by
  have nonneg : 0 ≤ inertia z := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hp : 0 < rate * inertia z := by rw [rate_mul_inertia hz h]; norm_num
  exact pos_of_mul_pos_left hp nonneg

theorem centre_affine (z : Positions) (a b : ℂ) :
    centre (fun i => a * z i + b) = a * centre z + b := by
  simp [centre, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem centre_orient (e : Bool) (σ : Equiv.Perm Label) (z : Positions) :
    centre (fun i => orient e (z (σ i))) = orient e (centre z) := by
  unfold centre
  rw [Equiv.sum_comp σ (fun i => orient e (z i))]
  cases e
  · rfl
  · simp [orient, map_sum, map_ofNat]

@[simp] theorem orient_sub (e : Bool) (x y : ℂ) :
    orient e (x-y) = orient e x - orient e y := by cases e <;> simp [orient]

@[simp] theorem normSq_orient (e : Bool) (x : ℂ) :
    Complex.normSq (orient e x) = Complex.normSq x := by cases e <;> simp [orient]

theorem force_affine (z : Positions) (a b : ℂ) (i : Label) :
    force (fun j => a*z j+b) i = (conj a)⁻¹ * force z i := by
  simp_rw [force_reciprocal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show a*z i+b-(a*z j+b) = a*(z i-z j) by ring, map_mul, mul_inv]

def UnitEquilibrium (w : Positions) : Prop :=
  Function.Injective w ∧ centre w = 0 ∧ ∀ i, force w i = w i

theorem UnitEquilibrium.isEquilibrium {w : Positions} (h : UnitEquilibrium w) :
    IsEquilibrium w := by
  exact ⟨h.1, 1, fun i => by simp [h.2.1, h.2.2 i]⟩

/-- Every physical equilibrium is similar to a centered solution with multiplier one. -/
theorem normalize {z : Positions} (hz : IsEquilibrium z) :
    ∃ w : Positions, Similar z w ∧ UnitEquilibrium w := by
  obtain ⟨inj, rate, h⟩ := hz
  have pos := rate_pos inj h
  let a : ℂ := (Real.sqrt rate : ℂ)
  have ha : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast (Real.sqrt_pos.mpr pos).ne'
  have ha2 : a*a = (rate : ℂ) := by
    dsimp [a]
    exact_mod_cast Real.mul_self_sqrt pos.le
  have hconj : conj a = a := Complex.conj_ofReal _
  let w : Positions := fun i => a*z i + -(a*centre z)
  refine ⟨w, ⟨Equiv.refl _, a, -(a*centre z), false, ha, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact inj (mul_left_cancel₀ ha (add_right_cancel hij))
  · exact (centre_affine z a _).trans (add_neg_cancel _)
  · intro i
    change force (fun j => a*z j + -(a*centre z)) i = a*z i + -(a*centre z)
    rw [force_affine, hconj, h i, ← ha2]
    field_simp
    ring

end EightVortex
