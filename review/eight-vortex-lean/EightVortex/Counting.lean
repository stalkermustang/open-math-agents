import EightVortex.Geometry

/-! Labeled physical configurations modulo direct similarities of the plane. -/

noncomputable section

open scoped BigOperators

namespace EightVortex

/-- Translations, rotations and positive scalings preserve every label. Reflection
and relabeling are deliberately absent at this intermediate stage of the count. -/
def LabelEquivalent (z w : Equilibrium) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, w.val i = a * z.val i + b

def labelledSetoid : Setoid Equilibrium where
  r := LabelEquivalent
  iseqv := by
    constructor
    · exact fun z => ⟨1, 0, one_ne_zero, fun i => by simp⟩
    · rintro z w ⟨a, b, ha, hw⟩
      exact ⟨a⁻¹, -a⁻¹*b, inv_ne_zero ha, fun i => by rw [hw]; field_simp; ring⟩
    · rintro z w v ⟨a, b, ha, hw⟩ ⟨c, d, hc, hv⟩
      exact ⟨c*a, c*b+d, mul_ne_zero hc ha, fun i => by rw [hv, hw]; ring⟩

abbrev Labelled := Quotient labelledSetoid

def shapeOf : Labelled → Shape :=
  Quotient.map id (by
    rintro z w ⟨a, b, ha, hw⟩
    exact ⟨Equiv.refl _, a, b, false, ha, hw⟩)

theorem shapeOf_surjective : Function.Surjective shapeOf := by
  intro q
  induction q using Quotient.inductionOn with
  | _ z => exact ⟨Quotient.mk labelledSetoid z, rfl⟩

end EightVortex
