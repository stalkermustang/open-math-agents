import EightVortex.Normalization
import EightVortex.Seeds

/-! Geometric meaning of the nineteen physical seed boxes.
These inequalities hold for every point in each box, including its boundary. -/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace EightVortex

theorem UnitEquilibrium.inertia_eq {z : Positions} (h : UnitEquilibrium z) :
    inertia z = 28 := by
  have h1 : Balances z 1 := fun i => by simp [h.2.1, h.2.2 i]
  simpa using rate_mul_inertia h.1 h1

theorem inertia_transform (z : Positions) (σ : Equiv.Perm Label) (a b : ℂ) (e : Bool) :
    inertia (fun i => a * orient e (z (σ i)) + b) = Complex.normSq a * inertia z := by
  unfold inertia
  rw [centre_affine, centre_orient]
  have eqn (i : Label) : a * orient e (z (σ i)) + b - (a * orient e (centre z) + b) =
      a * orient e (z (σ i) - centre z) := by rw [orient_sub]; ring
  simp_rw [eqn, Complex.normSq_mul, normSq_orient, ← Finset.mul_sum]
  rw [Equiv.sum_comp σ (fun i => Complex.normSq (z i - centre z))]

theorem unit_distance_perm {z w : Positions} (hz : UnitEquilibrium z)
    (hw : UnitEquilibrium w) (h : Similar z w) :
    ∃ σ : Equiv.Perm Label, ∀ i j,
      Complex.normSq (w i-w j) = Complex.normSq (z (σ i)-z (σ j)) := by
  obtain ⟨σ, a, b, e, _, transform⟩ := h
  have it := inertia_transform z σ a b e
  rw [← funext transform, hz.inertia_eq, hw.inertia_eq] at it
  have ha : Complex.normSq a = 1 := by linarith
  refine ⟨σ, fun i j => ?_⟩
  rw [transform i, transform j, show a * orient e (z (σ i)) + b - (a * orient e (z (σ j)) + b) =
    a * orient e (z (σ i)-z (σ j)) by rw [orient_sub]; ring]
  rw [Complex.normSq_mul, normSq_orient, ha, one_mul]

namespace Seeds

/-- The radius is 10⁻⁹ in ordinary coordinates. The source integers use a 10¹⁴ scale. -/
def InBox (k : Fin 19) (z : Positions) : Prop := ∀ i,
  |(scale : ℝ) * (z i).re - ((point k i).1 : ℝ)| ≤ (radius : ℝ) ∧
  |(scale : ℝ) * (z i).im - ((point k i).2 : ℝ)| ≤ (radius : ℝ)

private theorem component_bounds {x y : ℝ} {a b : ℤ}
    (hx : |x-(a:ℝ)| ≤ (radius:ℝ)) (hy : |y-(b:ℝ)| ≤ (radius:ℝ)) :
    (componentLow (a-b) : ℝ) ≤ (x-y)^2 ∧ (x-y)^2 ≤ (componentHigh (a-b) : ℝ) := by
  have err : |(x-y)-((a:ℝ)-(b:ℝ))| ≤ 2*(radius:ℝ) := calc
    _ = |(x-(a:ℝ))-(y-(b:ℝ))| := by congr 1; ring
    _ ≤ |x-(a:ℝ)| + |y-(b:ℝ)| := abs_sub _ _
    _ ≤ _ := by linarith
  have upperAbs : |x-y| ≤ |(a:ℝ)-(b:ℝ)| + 2*(radius:ℝ) := calc
    _ = |(a:ℝ)-(b:ℝ) + ((x-y)-((a:ℝ)-(b:ℝ)))| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add le_rfl err)
  have lowerAbs : |(a:ℝ)-(b:ℝ)| ≤ |x-y| + 2*(radius:ℝ) := calc
    _ = |(x-y)-((x-y)-((a:ℝ)-(b:ℝ)))| := by congr 1; ring
    _ ≤ _ := (abs_sub ..).trans (add_le_add le_rfl err)
  have hlo : max 0 (|(a:ℝ)-(b:ℝ)|-2*(radius:ℝ)) ≤ |x-y| :=
    max_le (abs_nonneg _) (by linarith)
  unfold componentLow componentHigh
  push_cast
  rw [← sq_abs (x-y)]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) hlo _, pow_le_pow_left₀ (abs_nonneg _) upperAbs _⟩

def scaledDistance (z : Positions) (i j : Label) : ℝ :=
  (scale:ℝ)^2 * Complex.normSq (z i-z j)

theorem pair_bounds {k : Fin 19} {z : Positions} (h : InBox k z) (i j : Label) :
    (pairLow k i j : ℝ) ≤ scaledDistance z i j ∧ scaledDistance z i j ≤ (pairHigh k i j : ℝ) := by
  obtain ⟨xlo, xhi⟩ := component_bounds (h i).1 (h j).1
  obtain ⟨ylo, yhi⟩ := component_bounds (h i).2 (h j).2
  have expr : scaledDistance z i j =
       ((scale:ℝ)*(z i).re-(scale:ℝ)*(z j).re)^2 +
       ((scale:ℝ)*(z i).im-(scale:ℝ)*(z j).im)^2 := by
    simp [scaledDistance, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [expr]
  unfold pairLow pairHigh
  push_cast
  exact ⟨add_le_add xlo ylo, add_le_add xhi yhi⟩

private theorem smaller_not_similar {k l : Fin 19} {z w : Positions}
    (hz : UnitEquilibrium z) (hw : UnitEquilibrium w)
    (bz : InBox k z) (bw : InBox l w) (lt : upper l < lower k) :
    ¬ Similar z w := by
  intro h
  obtain ⟨σ, hs⟩ := unit_distance_perm hz hw h
  let i := (nearestPair l).1
  let j := (nearestPair l).2
  obtain ⟨hne, hpair⟩ := checked_uppers l
  have hne' : σ i ≠ σ j := fun e => hne (σ.injective e)
  have low : (lower k : ℝ) ≤ scaledDistance z (σ i) (σ j) :=
    le_trans (by exact_mod_cast checked_lowers k (σ i) (σ j) hne') (pair_bounds bz _ _).1
  have high : scaledDistance w i j ≤ (upper l : ℝ) :=
    le_trans (pair_bounds bw _ _).2 (by exact_mod_cast hpair)
  have eqdist : scaledDistance w i j = scaledDistance z (σ i) (σ j) :=
    congrArg (fun t => (scale : ℝ)^2*t) (hs _ _)
  have impossible : (upper l : ℝ) < (lower k : ℝ) := by exact_mod_cast lt
  linarith

/-- Any normalized equilibria in distinct submitted boxes represent distinct shapes. -/
theorem boxes_distinguish {k l : Fin 19} {z w : Positions} (ne : k ≠ l)
    (hz : UnitEquilibrium z) (hw : UnitEquilibrium w) (bz : InBox k z) (bw : InBox l w) :
    ¬ Similar z w := by
  rcases checked_separation k l ne with lt | lt
  · exact fun h => smaller_not_similar hw hz bw bz lt (similar_symm h)
  · exact smaller_not_similar hz hw bz bw lt

theorem nineteen_of_box_roots (roots : ∀ k : Fin 19, ∃ z : Positions, UnitEquilibrium z ∧ InBox k z) :
    Nonempty (Fin 19 ↪ Shape) := by
  choose z hz hb using roots
  let f (k : Fin 19) := Quotient.mk shapeSetoid ⟨z k, (hz k).isEquilibrium⟩
  refine ⟨⟨f, fun {k l} e => ?_⟩⟩
  by_contra ne
  exact boxes_distinguish ne (hz k) (hz l) (hb k) (hb l) (Quotient.exact e)

end Seeds
end EightVortex
