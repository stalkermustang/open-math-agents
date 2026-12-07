import EightVortex.Coordinates

/-! A fixed point in each of nineteen parameter balls yields a physical equilibrium. -/

noncomputable section
open scoped BigOperators ComplexConjugate NNReal
namespace EightVortex.Newton

private def deltaAt (k : Fin 19) (u : Params) (i j : Label) := move k u i-move k u j
private def raw (k : Fin 19) (u : Params) (i : Label) := force (move k u) i - move k u i

private theorem linear_action (k : Fin 19) (u v : Params) (i : Label) :
    (∑ t, J k i t * ((u t-v t : ℝ):ℂ)) =
    -(move k u i - move k v i) - ∑ j, (G k i j)^2*conj (deltaAt k u i j-deltaAt k v i j) := by
  have difference (j : Label) : deltaAt k u i j-deltaAt k v i j =
      ∑ t, (A k i t-A k j t)*((u t-v t : ℝ):ℂ) := calc
    _ = (move k u i-move k v i)-(move k u j-move k v j) := by unfold deltaAt; ring
    _ = _ := by simp only [move_diff, sub_mul, Finset.sum_sub_distrib]
  have double : (∑ t, (∑ j, (G k i j)^2 * conj (A k i t-A k j t)) * ((u t-v t:ℝ):ℂ)) =
      ∑ j, (G k i j)^2*conj (deltaAt k u i j-deltaAt k v i j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [difference, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_mul, Complex.conj_ofReal]
    ring
  simp only [J, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    double, move_diff]

private theorem raw_error (k : Fin 19) {u v : Params} (hu : u ∈ parameterBall)
    (hv : v ∈ parameterBall) (i : Label) :
    ‖raw k u i-raw k v i-(∑ t, J k i t*((u t-v t : ℝ):ℂ))‖ ≤ (1/100:ℝ)*dist u v := by
  let err (j : Label) := response (deltaAt k u i j) - response (deltaAt k v i j) +
    (G k i j)^2*conj (deltaAt k u i j-deltaAt k v i j)
  have each (j : Label) : ‖err j‖ ≤ (240/1000000000:ℝ)*(4000*dist u v) := by
    by_cases h : i=j
    · subst j
      simp [err, deltaAt, response, dist_nonneg]
    · obtain ⟨xu, _, ex⟩ := pair_at k hu h
      obtain ⟨xv, vy, ey⟩ := pair_at k hv h
      exact (reciprocal_secant xu xv (G_small k i j) vy ex ey).trans <|
        mul_le_mul_of_nonneg_left (delta_move_norm k u v i j) (by norm_num)
  have eqn : raw k u i-raw k v i-(∑ t, J k i t*((u t-v t : ℝ):ℂ)) = ∑ j, err j := by
    rw [linear_action]
    simp only [raw, force_reciprocal, err, deltaAt, response,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [eqn]
  calc
    _ ≤ ∑ j, ‖err j‖ := norm_sum_le .. 
    _ ≤ ∑ _j : Label, (240/1000000000:ℝ)*(4000*dist u v) := Finset.sum_le_sum fun j _ => each j
    _ ≤ _ := by norm_num; linarith [dist_nonneg (x := u) (y := v)]

private theorem gauss_error (k : Fin 19) {u v : Params} (hu : u ∈ parameterBall)
    (hv : v ∈ parameterBall) (e : Coord) :
    |gaugedField (move k u) e - gaugedField (move k v) e - ∑ t, jac k e t*(u t-v t)|
        ≤ (1/100:ℝ)*dist u v := by
  by_cases h : e=gauge
  · subst e
    simp only [gaugedField, gauge, ↓reduceIte, jac]
    have hm := congrArg (component true) (move_diff k u v 7)
    simp only [component_sub, component_sum, component_mul_real] at hm
    change |component true (move k u 7)-component true (move k v 7)-
      ∑ t, component true (A k 7 t)*(u t-v t)| ≤ _
    rw [hm, sub_self, abs_zero]
    positivity
  · have est := (abs_component_le e.2 _).trans (raw_error k hu hv e.1)
    simpa only [component_sub, component_sum, component_mul_real, raw,
      gaugedField, jac, show (7,true) = gauge from rfl, if_neg h] using est

def step (k : Fin 19) (u : Params) : Params := fun i => u i-gaugedField (move k u) i

theorem step_lipschitz (k : Fin 19) {u v : Params} (hu : u ∈ parameterBall) (hv : v ∈ parameterBall) :
    dist (step k u) (step k v) ≤ (1/2:ℝ)*dist u v := by
  apply (dist_pi_le_iff (by positivity)).2
  intro e
  have rowsum : (∑ t : Coord, |(if e=t then 1 else 0)-jac k e t|) ≤ (16/1000:ℝ) := calc
    _ ≤ ∑ _t : Coord, (1/1000:ℝ) := Finset.sum_le_sum fun t _ => jac_close k e t
    _ = _ := by norm_num [Coord, Fintype.card_prod]
  have lelin := dot_bound _ (fun t => u t-v t) rowsum dist_nonneg (coord_le_dist u v)
  have delta_id : (∑ t, ((if e=t then 1 else 0)-jac k e t)*(u t-v t)) =
      (u e-v e) - ∑ t, jac k e t*(u t-v t) := by
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul]
  rw [delta_id] at lelin
  set linear := ∑ t, jac k e t*(u t-v t)
  have rem := gauss_error k hu hv e
  change |gaugedField (move k u) e-gaugedField (move k v) e-linear| ≤ _ at rem
  change |u e-v e-linear| ≤ _ at lelin
  rw [Real.dist_eq]
  change |(u e-gaugedField (move k u) e)-(v e-gaugedField (move k v) e)| ≤ _
  calc
    _ = |(u e-v e-linear)-(gaugedField (move k u) e-gaugedField (move k v) e-linear)| := by congr 1; ring
    _ ≤ _ := (abs_sub ..).trans (by linarith [dist_nonneg (x := u) (y := v)])

theorem centre_residual (k : Fin 19) : dist (step k 0) 0 ≤ 1/5000000000000 := by
  apply (dist_pi_le_iff (by norm_num)).2
  intro e
  simp only [step, Pi.zero_apply, zero_sub, Real.dist_eq, sub_zero, abs_neg]
  by_cases h : e = gauge
  · subst e
    simp [gaugedField, gauge, move_zero, C, ← Complex.ofReal_intCast, embed, (gauge_data k).1]
  · have each (j : Label) :
        ‖response (C k e.1-C k j) - G k e.1 j‖ ≤ 4/1000000000000000000 := by
      by_cases he : e.1 = j
      · subst j; norm_num [G_diag, response]
      · have hh := (reciprocal_error (G_small k e.1 j) (G_accurate k he) (by norm_num)).2.2
        linarith
    have d : ‖∑ j, (response (C k e.1-C k j)-G k e.1 j)‖ ≤ 32/1000000000000000000 := calc
      _ ≤ ∑ j, ‖response (C k e.1-C k j)-G k e.1 j‖ := norm_sum_le ..
      _ ≤ ∑ _j : Label, (4/1000000000000000000:ℝ) := Finset.sum_le_sum fun j _ => each j
      _ = _ := by norm_num
    have hh := (abs_component_le e.2 _).trans d
    rw [Finset.sum_sub_distrib, component_sub] at hh
    have hc := C_error k e
    rw [component_sub] at hc
    have sumest := (abs_add_le
      (component e.2 (∑ j, response (C k e.1-C k j))-component e.2 (∑ j, G k e.1 j))
      (component e.2 (∑ j, G k e.1 j)-component e.2 (C k e.1)))
    simp only [sub_add_sub_cancel] at sumest
    change |gaugedField (move k 0) e| ≤ _
    simp only [gaugedField, show (7,true) = gauge from rfl, if_neg h, force_reciprocal,
      move_zero, component_sub]
    change |component e.2 (∑ j, response (C k e.1-C k j))-component e.2 (C k e.1)| ≤ _
    linarith

theorem physical_box_root (k : Fin 19) : ∃ z : Positions, UnitEquilibrium z ∧ Seeds.InBox k z := by
  have zero_mem : (0 : Params) ∈ parameterBall := Metric.mem_closedBall_self (by norm_num)
  have maps : Set.MapsTo (step k) parameterBall parameterBall := by
    intro u hu
    have hd : dist u 0 ≤ 1/1000000000000 := hu
    show dist (step k u) 0 ≤ 1/1000000000000
    linarith [dist_triangle (step k u) (step k 0) 0, step_lipschitz k hu zero_mem, centre_residual k]
  have contract : ContractingWith (1/2 : ℝ≥0) (maps.restrict (step k) parameterBall parameterBall) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    exact step_lipschitz k x.property y.property
  obtain ⟨u, hu, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps contract zero_mem (edist_ne_top _ _)
  have allzero (e : Coord) : gaugedField (move k u) e = 0 := by
    have hx := congrFun hfix.eq e
    change u e-gaugedField (move k u) e = u e at hx
    linarith
  have hi : Function.Injective (move k u) := by
    intro i j eqn
    by_contra ne
    exact (pair_at k hu ne).1 (sub_eq_zero.mpr eqn)
  exact ⟨move k u, unit_of_gauged hi (positive_anchor k (move_in_box k hu)) allzero, move_in_box k hu⟩

/-- Unconditional lower bound for the exact physical quotient of the problem. -/
theorem at_least_nineteen : Nonempty (Fin 19 ↪ Shape) := Seeds.nineteen_of_box_roots physical_box_root

end EightVortex.Newton
