import EightVortex.ComplexChart
import EightVortex.PhysicalCount

/-! Precise remaining global obligations for the unrestricted counting proof. -/

noncomputable section
namespace EightVortex
open Chart Orbits

/-- The entire finite complex zero set and the budget consumed by critical
points at infinity fit together in the generic degree. This is an open obligation. -/
def GlobalCapacity : Prop := Nonempty ((ComplexRoot ⊕ Fin 3386880) ↪ Fin 70732080)

/-- Two disjoint collections of finite chart roots, of the stated sizes, carry
no physical solution. This is an open obligation. -/
def NonphysicalExclusions : Prop :=
  Nonempty ((Fin 9838080 ⊕ Fin 56911680) ↪ NonphysicalRoot)

/-- A proof of these two geometrically specified bounds would settle the exact
list with the particular nineteen box representatives constructed in this project. -/
theorem complete_if_global_bounds (global : GlobalCapacity) (excluded : NonphysicalExclusions) :
    Function.Bijective listedShape := by
  classical
  obtain ⟨g⟩ := global
  obtain ⟨e⟩ := excluded
  have : Finite ComplexRoot := Finite.of_injective (fun l : ComplexRoot => g (Sum.inl l))
    (g.injective.comp Sum.inl_injective)
  let _ : Fintype ComplexRoot := Fintype.ofFinite _
  have : Finite Labelled := Finite.of_injective physicalEquiv physicalEquiv.injective
  let _ : Fintype Labelled := Fintype.ofFinite _
  have hc := Fintype.card_le_of_embedding g
  have he := Fintype.card_le_of_embedding e
  have split := Fintype.card_congr (Equiv.sumCompl (fun s : ComplexRoot => IsEquilibrium s.val))
  have hp := Fintype.card_congr physicalEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at hc he split
  change Fintype.card PhysicalRoot + Fintype.card NonphysicalRoot = Fintype.card ComplexRoot at split
  apply complete_of_labelled_cap
  omega

theorem exact_if_global_bounds (global : GlobalCapacity) (excluded : NonphysicalExclusions) :
    ExactlyNineteen :=
  ⟨(Equiv.ofBijective listedShape (complete_if_global_bounds global excluded)).symm⟩

end EightVortex
