import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Physical configurations and their unlabelled similarity classes. -/

noncomputable section

open scoped BigOperators ComplexConjugate

namespace EightVortex

abbrev Label := Fin 8
abbrev Positions := Label → ℂ

def centre (z : Positions) : ℂ := (∑ i, z i) / 8

/-- The sum omits the vortex on which the force acts. All circulations are one. -/
def force (z : Positions) (i : Label) : ℂ :=
  ∑ j ∈ Finset.univ.erase i, (z i - z j) / (Complex.normSq (z i - z j) : ℂ)

def Balances (z : Positions) (rate : ℝ) : Prop :=
  ∀ i, force z i = (rate : ℂ) * (z i - centre z)

def IsEquilibrium (z : Positions) : Prop :=
  Function.Injective z ∧ ∃ rate : ℝ, Balances z rate

def orient : Bool → ℂ → ℂ
  | false, z => z
  | true, z => conj z

@[simp] theorem orient_zero (e : Bool) : orient e 0 = 0 := by cases e <;> simp [orient]
@[simp] theorem orient_add (e : Bool) (x y : ℂ) :
    orient e (x + y) = orient e x + orient e y := by cases e <;> simp [orient]
@[simp] theorem orient_mul (e : Bool) (x y : ℂ) :
    orient e (x*y) = orient e x * orient e y := by cases e <;> simp [orient]
@[simp] theorem orient_involutive (e : Bool) (x : ℂ) : orient e (orient e x) = x := by
  cases e <;> simp [orient]
@[simp] theorem orient_comp (e f : Bool) (x : ℂ) :
    orient e (orient f x) = orient (e.xor f) x := by cases e <;> cases f <;> simp [orient]
theorem orient_ne_zero (e : Bool) {a : ℂ} (ha : a ≠ 0) : orient e a ≠ 0 := by
  intro h
  have h' := congrArg (orient e) h
  exact ha (by simpa using h')

/-- A nonzero complex multiplier rotates and rescales, the offset translates,
the Boolean optionally reflects, and the permutation relabels all eight vortices. -/
def Similar (z w : Positions) : Prop :=
  ∃ (σ : Equiv.Perm Label) (a b : ℂ) (e : Bool),
    a ≠ 0 ∧ ∀ i, w i = a * orient e (z (σ i)) + b

@[refl] theorem similar_refl (z : Positions) : Similar z z := by
  exact ⟨Equiv.refl _, 1, 0, false, one_ne_zero, fun i => by simp [orient]⟩

@[symm] theorem similar_symm {z w : Positions} (h : Similar z w) : Similar w z := by
  obtain ⟨σ, a, b, e, ha, h⟩ := h
  have hn := orient_ne_zero e ha
  refine ⟨σ.symm, (orient e a)⁻¹, -(orient e a)⁻¹ * orient e b, e, inv_ne_zero hn, ?_⟩
  intro i
  rw [h (σ.symm i), σ.apply_symm_apply, orient_add, orient_mul, orient_involutive]
  field_simp
  ring

@[trans] theorem similar_trans {z w v : Positions} (h : Similar z w)
    (h' : Similar w v) : Similar z v := by
  obtain ⟨σ, a, b, e, ha, h⟩ := h
  obtain ⟨τ, c, d, f, hc, h'⟩ := h'
  refine ⟨τ.trans σ, c * orient f a, c * orient f b + d, f.xor e,
    mul_ne_zero hc (orient_ne_zero f ha), ?_⟩
  intro i
  rw [h' i, h (τ i), orient_add, orient_mul, orient_comp]
  simp only [Equiv.trans_apply]
  ring

abbrev Equilibrium := {z : Positions // IsEquilibrium z}

def shapeSetoid : Setoid Equilibrium where
  r z w := Similar z.val w.val
  iseqv := ⟨fun z => similar_refl z.val, similar_symm, similar_trans⟩

abbrev Shape := Quotient shapeSetoid

/-- A bijection expresses both finiteness and the exact count without assuming finiteness. -/
def ExactlyNineteen : Prop := Nonempty (Shape ≃ Fin 19)

/-- The ordinary list formulation of the same target, with existence and uniqueness
of the representative for every equilibrium. -/
theorem exactlyNineteen_iff_list : ExactlyNineteen ↔
    ∃ rep : Fin 19 → Equilibrium, ∀ z : Equilibrium, ∃! i, Similar (rep i).val z.val := by
  classical
  constructor
  · rintro ⟨e⟩
    let rep : Fin 19 → Equilibrium := fun i => (e.symm i).out
    have hrep (i : Fin 19) : Quotient.mk shapeSetoid (rep i) = e.symm i :=
      Quotient.out_eq _
    refine ⟨rep, fun z => ⟨e (Quotient.mk shapeSetoid z), ?_, ?_⟩⟩
    · apply Quotient.exact (s := shapeSetoid)
      rw [hrep, e.symm_apply_apply]
    · intro i hi
      have hq := Quotient.sound (s := shapeSetoid) hi
      change Quotient.mk shapeSetoid (rep i) = Quotient.mk shapeSetoid z at hq
      rw [hrep] at hq
      simpa using congrArg e hq
  · rintro ⟨rep, hrep⟩
    let f : Fin 19 → Shape := fun i => Quotient.mk shapeSetoid (rep i)
    have hinj : Function.Injective f := by
      intro i j h
      have hij : Similar (rep i).val (rep j).val := Quotient.exact h
      exact (hrep (rep j)).unique hij (similar_refl _)
    have hsurj : Function.Surjective f := by
      intro z
      induction z using Quotient.inductionOn with
      | _ w =>
        obtain ⟨i, hi, _⟩ := hrep w
        exact ⟨i, Quotient.sound (s := shapeSetoid) hi⟩
    exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

end EightVortex

namespace OMA.Physics.relative_equilibria_eight_identical_point_vortices

/-- Standalone local draft for statement review. Both infinitude and a different
finite count would falsify this proposition. -/
def Statement : Prop := EightVortex.ExactlyNineteen

end OMA.Physics.relative_equilibria_eight_identical_point_vortices
