import EightVortex.NewtonBounds
import EightVortex.Boxes
import EightVortex.Reciprocal
import Mathlib.Topology.MetricSpace.Contracting

/-! An affine change of variables turns a small parameter ball into a subset
of its submitted physical box. The preconditioner need only satisfy the
verified estimates. Its invertibility is never assumed. -/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace EightVortex.Newton

abbrev Params := Coord → ℝ
def parameterBall : Set Params := Metric.closedBall 0 (1/1000000000000)

def move (k : Fin 19) (u : Params) (i : Label) : ℂ :=
  C k i + ∑ t, A k i t * (u t : ℂ)

@[simp] theorem move_zero (k : Fin 19) (i : Label) : move k 0 i = C k i := by simp [move]

theorem move_diff (k : Fin 19) (u v : Params) (i : Label) :
    move k u i - move k v i = ∑ t, A k i t * ((u t-v t : ℝ):ℂ) := by
  simp [move, mul_sub, Finset.sum_sub_distrib]

theorem dot_bound {ι} [Fintype ι] (x y : ι → ℝ) {m s : ℝ}
    (hm : (∑ t, |x t|) ≤ m) (hs : 0 ≤ s) (hy : ∀ t, |y t| ≤ s) :
    |∑ t, x t*y t| ≤ m*s := calc
  _ ≤ ∑ t, |x t*y t| := by
    simpa only [Real.norm_eq_abs] using (norm_sum_le Finset.univ (fun t : ι => x t*y t))
  _ ≤ ∑ t, |x t| * s := Finset.sum_le_sum fun t _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy t) (abs_nonneg _)
  _ = (∑ t, |x t|)*s := (Finset.sum_mul ..).symm
  _ ≤ _ := mul_le_mul_of_nonneg_right hm hs

theorem coord_le_dist (u v : Params) (t : Coord) : |u t-v t| ≤ dist u v := by
  simpa only [Real.dist_eq] using dist_le_pi_dist u v t

theorem move_component (k : Fin 19) (u v : Params) (e : Coord) :
    |component e.2 (move k u e.1 - move k v e.1)| ≤ 1000 * dist u v := by
  rw [move_diff, component_sum]
  simp only [component_mul_real]
  exact dot_bound _ _ (A_row k e) dist_nonneg (coord_le_dist u v)

theorem move_norm (k : Fin 19) (u v : Params) (i : Label) :
    ‖move k u i - move k v i‖ ≤ 2000 * dist u v := by
  have x := move_component k u v (i,false)
  have y := move_component k u v (i,true)
  change |(move k u i - move k v i).re| ≤ _ at x
  change |(move k u i - move k v i).im| ≤ _ at y
  linarith [Complex.norm_le_abs_re_add_abs_im (move k u i - move k v i)]

theorem delta_move_norm (k : Fin 19) (u v : Params) (i j : Label) :
    ‖(move k u i-move k u j)-(move k v i-move k v j)‖ ≤ 4000*dist u v := calc
  _ = ‖(move k u i-move k v i)-(move k u j-move k v j)‖ := by congr 1; ring
  _ ≤ ‖move k u i-move k v i‖+‖move k u j-move k v j‖ := norm_sub_le .. 
  _ ≤ _ := by linarith [move_norm k u v i, move_norm k u v j]

theorem move_in_box (k : Fin 19) {u : Params} (hu : u ∈ parameterBall) :
    Seeds.InBox k (move k u) := by
  have hdist : dist u 0 ≤ 1/1000000000000 := hu
  have coord (i : Label) (b : Bool) :
      |(Seeds.scale:ℝ) * component b (move k u i) - ((part b (Seeds.point k i):ℤ):ℝ)| ≤
        (Seeds.radius:ℝ) := by
    have h := move_component k u 0 (i,b)
    simp only [move_zero, component_sub, C, component_quotient] at h
    have hs : (0:ℝ) < Seeds.scale := by norm_num [Seeds.scale]
    have eqn : (Seeds.scale:ℝ) * component b (move k u i) - ((part b (Seeds.point k i):ℤ):ℝ) =
        (Seeds.scale:ℝ) * (component b (move k u i)-((part b (Seeds.point k i):ℤ):ℝ)/Seeds.scale) := by
      field_simp
    rw [eqn, abs_mul, abs_of_pos hs]
    calc
      _ ≤ (Seeds.scale:ℝ)*(1000*dist u 0) := mul_le_mul_of_nonneg_left h hs.le
      _ ≤ _ := by norm_num [Seeds.scale, Seeds.radius] at *; linarith
  exact fun i => ⟨coord i false, coord i true⟩

theorem pair_at (k : Fin 19) {u : Params} (hu : u ∈ parameterBall) {i j : Label} (hne : i ≠ j) :
    move k u i - move k u j ≠ 0 ∧ ‖response (move k u i - move k u j)‖ ≤ 4 ∧
    ‖response (move k u i - move k u j) - G k i j‖ ≤ 40/1000000000 := by
  apply reciprocal_product_near (G_small k i j) (G_accurate k hne)
  have hh := delta_move_norm k u 0 i j
  simp only [move_zero] at hh
  have hdist : dist u 0 ≤ 1/1000000000000 := hu
  linarith

theorem positive_anchor (k : Fin 19) {z : Positions} (bz : Seeds.InBox k z) : 0 < (z 7).re := by
  have h := (abs_le.mp (bz 7).1).1
  have hh : (Seeds.radius:ℝ) < ((Seeds.point k 7).1:ℝ) := by exact_mod_cast (gauge_data k).2
  norm_num [Seeds.scale] at h
  linarith

end EightVortex.Newton
