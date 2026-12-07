import EightVortex.Normalization
import Mathlib.Analysis.Complex.Norm

/-! Restoring the equation removed to fix the orientation of a configuration. -/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace EightVortex

theorem sum_force (z : Positions) : ∑ i, force z i = 0 := by
  let p (i j : Label) := (conj (z i - z j))⁻¹
  have skew (i j : Label) : p j i = -p i j := by
    simp [p, ← inv_neg, neg_sub]
  have h : (∑ i, ∑ j, p i j) = ∑ i, ∑ j, p j i := Finset.sum_comm
  have negated : (∑ i, ∑ j, p j i) = -(∑ i, ∑ j, p i j) := calc
    _ = ∑ i, ∑ j, -p i j := Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => skew i j
    _ = _ := by simp
  have h' := h.trans negated
  simp_rw [force_reciprocal]
  change (∑ i, ∑ j, p i j) = 0
  linear_combination (1/2 : ℂ) * h'

def component (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

@[simp] theorem component_add (b : Bool) (z w : ℂ) :
    component b (z+w) = component b z + component b w := by cases b <;> rfl
@[simp] theorem component_sub (b : Bool) (z w : ℂ) :
    component b (z-w) = component b z - component b w := by cases b <;> rfl
@[simp] theorem component_zero (b : Bool) : component b 0 = 0 := by cases b <;> rfl
@[simp] theorem component_mul_real (b : Bool) (z : ℂ) (t : ℝ) :
    component b (z*(t:ℂ)) = component b z * t := by cases b <;> simp [component]
theorem abs_component_le (b : Bool) (z : ℂ) : |component b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

theorem component_sum {ι} [Fintype ι] (b : Bool) (f : ι → ℂ) :
    component b (∑ i, f i) = ∑ i, component b (f i) := by
  cases b <;> simp [component]

def gaugedField (z : Positions) (v : Label × Bool) : ℝ :=
  if v = (7,true) then (z 7).im else component v.2 (force z v.1 - z v.1)

theorem unit_of_gauged {z : Positions} (hi : Function.Injective z) (ha : 0 < (z 7).re)
    (hf : ∀ v, gaugedField z v = 0) : UnitEquilibrium z := by
  let residual (i : Label) := force z i-z i
  have hre (i : Label) : (residual i).re = 0 := by
    simpa [residual, gaugedField, component] using hf (i, false)
  have him (i : Label) (h : i ≠ 7) : (residual i).im = 0 := by
    simpa [residual, gaugedField, component, h] using hf (i, true)
  have hex (i : Label) (h : i ≠ 7) : residual i = 0 :=
    Complex.ext (hre _) (him _ h)
  have torque : (∑ i, conj (z i)*residual i).im = 0 := by
    simp_rw [residual, mul_sub, Finset.sum_sub_distrib]
    have hv := virial z hi 0
    simp only [sub_zero] at hv
    simp_rw [hv, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum]
    norm_num
  have hsum : (∑ i, conj (z i)*residual i) = conj (z 7)*residual 7 :=
    Finset.sum_eq_single 7 (fun j _ hj => by simp [hex j hj]) (by simp)
  rw [hsum, Complex.mul_im, Complex.conj_re, Complex.conj_im, hre, mul_zero, add_zero] at torque
  have h7 := (mul_eq_zero.mp torque).resolve_left ha.ne'
  have zeros (i : Label) : force z i = z i := by
    apply sub_eq_zero.mp
    by_cases he : i = 7
    · subst i; exact Complex.ext (hre _) h7
    · exact hex i he
  have summation := sum_force z
  simp_rw [zeros] at summation
  exact ⟨hi, by simp [centre, summation], zeros⟩

end EightVortex
