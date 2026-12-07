import EightVortex.ComplexChart

/-! Removing two redundant force equations in the complex chart. -/
noncomputable section
open scoped BigOperators ComplexConjugate
namespace EightVortex.Chart

theorem sum_f (s : Positions) : ∑ i, f s i = 0 := by
  have neg (i j : Label) : (s j-s i)⁻¹ = -(s i-s j)⁻¹ := by rw [← inv_neg]; congr 1; ring
  have swap : (∑ i, ∑ j, (s j-s i)⁻¹) = ∑ i, ∑ j, (s i-s j)⁻¹ := Finset.sum_comm
  have antisym : (∑ i, ∑ j, (s j-s i)⁻¹) = -(∑ i, ∑ j, (s i-s j)⁻¹) := calc
    _ = ∑ i, ∑ j, -((s i-s j)⁻¹) := Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun j _ => neg i j))
    _ = _ := by simp only [Finset.sum_neg_distrib]
  unfold f
  linear_combination (1/2:ℂ) * (antisym - swap)

theorem moment_f (s : Positions) (hs : Function.Injective s) (c : ℂ) :
    ∑ i, (s i-c)*f s i = 28 := by
  have hh := congrArg (starRingEnd ℂ) (virial s hs c)
  simpa only [map_sum, map_mul, starRingEnd_self_apply, ← conjugate_force,
    map_ofNat] using hh

def residual (s : Positions) (i : Label) : ℂ := f (f s) i - (s i-centre s)

theorem sum_residual (s : Positions) : ∑ i, residual s i = 0 := by
  simp [residual, Finset.sum_sub_distrib, sum_f, centre]
  ring

theorem moment_residual (s : Positions) (hs : Function.Injective s)
    (hw : Function.Injective (f s)) : ∑ i, f s i * residual s i = 0 := by
  have h1 := moment_f (f s) hw 0
  simp only [sub_zero] at h1
  simp only [residual, mul_sub, Finset.sum_sub_distrib, h1]
  rw [← Finset.sum_sub_distrib]
  have h2 := moment_f s hs (centre s)
  simp only [sub_mul, Finset.sum_sub_distrib] at h2
  simp only [mul_comm (f s _)]
  simp only [Finset.sum_sub_distrib]
  linear_combination -h2

private theorem sum_except {p q : Label} (hpq : p ≠ q) (v : Label → ℂ)
    (hv : ∀ i, i ≠ p → i ≠ q → v i = 0) : ∑ i, v i = v p + v q := by
  have h : ∀ i, v i = (if i=p then v p else 0) + (if i=q then v q else 0) := by
    intro i
    by_cases h : i=p
    · subst i; simp [hpq]
    by_cases h' : i=q
    · subst i; simp [hpq.symm]
    simp [h, h', hv i h h']
  calc
    _ = ∑ i, ((if i=p then v p else 0) + (if i=q then v q else 0)) := Finset.sum_congr rfl (fun i _ => h i)
    _ = _ := by simp [Finset.sum_add_distrib]

/-- With distinct coordinates and distinct forces, any six rows determine the
remaining two. The omitted labels can be chosen separately for each box. -/
theorem six_rows_iff (s : Positions) (hs : Function.Injective s) (hw : Function.Injective (f s))
    {p q : Label} (hpq : p ≠ q) : (∀ i, residual s i = 0) ↔
    ∀ i, i ≠ p → i ≠ q → residual s i = 0 := by
  refine ⟨fun h i _ _ => h i, fun h => ?_⟩
  have a := (sum_except hpq (residual s) h).symm.trans (sum_residual s)
  have b := (sum_except hpq (fun i => f s i * residual s i)
    (fun i hi hj => by rw [h i hi hj, mul_zero])).symm.trans (moment_residual s hs hw)
  have c : (f s p-f s q)*residual s p = 0 := by linear_combination b - f s q * a
  have hp := (mul_eq_zero.mp c).resolve_left (sub_ne_zero.mpr (hw.ne hpq))
  rw [hp, zero_add] at a
  intro i
  by_cases hi : i=p
  · simpa [hi] using hp
  by_cases hj : i=q
  · simpa [hj] using a
  exact h i hi hj

end EightVortex.Chart
