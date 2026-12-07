import EightVortex.NewtonData

/-! Necessary integer tests for anchor images of a symmetry of a physical root. -/

open scoped BigOperators
namespace EightVortex.Orbits
open EightVortex.Newton

def oriented (e : Bool) (p : GaussianPair) := if e then gconj p else p
def close (p q : GaussianPair) : Prop :=
  |p.1-q.1| ≤ 100*Seeds.scale*Seeds.radius ∧ |p.2-q.2| ≤ 100*Seeds.scale*Seeds.radius
instance (p q : GaussianPair) : Decidable (close p q) := inferInstanceAs (Decidable (_ ∧ _))

def possible (k : Fin 19) (m : Bool × Label) : Prop :=
  let p := Seeds.point k
  Seeds.scale ≤ |(p m.2).1| + |(p m.2).2| ∧
  ∀ i : Label, ∃ j : Label, close (gmul (p m.2) (oriented m.1 (p i)))
    (gmul (oriented m.1 (p 7)) (p j))
instance (k m) : Decidable (possible k m) := inferInstanceAs (Decidable (_ ∧ _))

def anchors (k : Fin 19) := Finset.univ.filter (possible k)
def orbitSize (k : Fin 19) := 80640 / (anchors k).card

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem seed_magnitudes : ∀ k i, |(Seeds.point k i).1| + |(Seeds.point k i).2| ≤ 8*Seeds.scale := by decide
theorem anchor_large : ∀ k, 3*Seeds.scale+2*Seeds.radius ≤ 2*(Seeds.point k 7).1 := by decide
theorem anchor_counts : ∀ k, 0 < (anchors k).card ∧
    orbitSize k * (anchors k).card = 80640 := by decide
theorem total_orbit_size : ∑ k, orbitSize k = 595440 := by decide
theorem chiral_anchor_excluded :
    ∀ i : Label, ¬ possible 7 (true,i) := by decide
theorem eighth_proper_anchor : ∀ i : Label, possible 7 (false,i) → i=7 := by decide

end EightVortex.Orbits
