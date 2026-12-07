import EightVortex.Classification
import EightVortex.Boundary
import EightVortex.Polygons

/-! Verified results and the local proposal for the site's formal target. -/

namespace OMA.Physics.relative_equilibria_eight_identical_point_vortices

/-- Proposed settlement statement, pending maintainer review. -/
def Statement : Prop := EightVortex.ExactlyNineteen

/-- Nineteen pairwise inequivalent physical configurations exist. -/
theorem at_least_nineteen : Nonempty (Fin 19 ↪ EightVortex.Shape) :=
  EightVortex.Newton.at_least_nineteen

end OMA.Physics.relative_equilibria_eight_identical_point_vortices
