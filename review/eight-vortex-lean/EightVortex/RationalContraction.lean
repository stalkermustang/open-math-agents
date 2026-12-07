import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A certificate for fourteen equations, each consisting of an affine form
and seven reciprocals of affine forms. It works over the reals and the complex
numbers. The input change of variables need not be proved invertible. -/
noncomputable section
open scoped BigOperators NNReal
namespace EightVortex.RationalContraction

abbrev Row := Fin 14
abbrev Term := Fin 7
abbrev radius : ℝ := 1 / 10^55
abbrev ceiling : ℝ := 10^8

structure Model (K : Type*) [NormedField K] where
  b : Row → K
  l : Row → Row → K
  d : Row → Term → K
  a : Row → Term → Row → K
  g : Row → Term → K

variable {K : Type*} [NormedField K]

def dot (v u : Row → K) := ∑ j, v j * u j

def denom (m : Model K) (u : Row → K) (i : Row) (t : Term) := m.d i t + dot (m.a i t) u

def field (m : Model K) (u : Row → K) (i : Row) :=
  m.b i + dot (m.l i) u + ∑ t, (denom m u i t)⁻¹

def linear (m : Model K) (i j : Row) := m.l i j - ∑ t, (m.g i t)^2 * m.a i t j

structure Valid (m : Model K) : Prop where
  slope : ∀ i t j, ‖m.a i t j‖ ≤ ceiling
  approx : ∀ i t, ‖m.g i t‖ ≤ ceiling
  inverse : ∀ i t, ‖1 - m.d i t * m.g i t‖ ≤ 1 / 10^100
  centre : ∀ i, ‖m.b i + ∑ t, m.g i t‖ ≤ 1 / 10^60
  jac : ∀ i j, ‖(if i=j then (1:K) else 0) - linear m i j‖ ≤ 1/1000

private theorem dot_bound {v u : Row → K} {M e : ℝ} (hm : ∀ j, ‖v j‖ ≤ M)
    (he : ∀ j, ‖u j‖ ≤ e) : ‖dot v u‖ ≤ 14*M*e := calc
  _ ≤ ∑ j, ‖v j*u j‖ := norm_sum_le ..
  _ ≤ ∑ _j : Row, M*e := Finset.sum_le_sum fun j _ => by
    rw [norm_mul]; exact mul_le_mul (hm j) (he j) (norm_nonneg _) ((norm_nonneg _).trans (hm j))
  _ = _ := by simp [Row]; ring

theorem dot_sub (v u z : Row → K) : dot v u - dot v z = dot v (u-z) := by
  simp [dot, mul_sub, Finset.sum_sub_distrib]

def parameterBall (K : Type*) [NormedField K] : Set (Row → K) := Metric.closedBall 0 radius

theorem coord_le {u : Row → K} (hu : u ∈ parameterBall K) (j : Row) : ‖u j‖ ≤ radius := by
  have hd : dist u 0 ≤ radius := hu
  simpa using (dist_le_pi_dist u 0 j).trans hd

private theorem delta_le (u z : Row → K) (j : Row) : ‖(u-z) j‖ ≤ dist u z := by
  simpa only [Pi.sub_apply, ← dist_eq_norm] using dist_le_pi_dist u z j

private theorem reciprocal_cert {x g : K} {e : ℝ} (hg : ‖g‖ ≤ ceiling)
    (he : ‖1-x*g‖ ≤ e) (small : e ≤ 1/2) :
    x ≠ 0 ∧ ‖x⁻¹‖ ≤ 2*ceiling ∧ ‖x⁻¹-g‖ ≤ (2*ceiling)*e := by
  have htri := norm_sub_le (1-x*g) (-(x*g))
  have h : (1:ℝ) ≤ ‖1-x*g‖ + ‖x‖*‖g‖ := by
    simpa [sub_neg_eq_add, norm_mul] using htri
  have bound := mul_le_mul_of_nonneg_left hg (norm_nonneg x)
  have lo : 1/(2*ceiling) ≤ ‖x‖ := by norm_num [ceiling] at *; linarith
  have nz : x ≠ 0 := fun hx => by rw [hx, norm_zero] at lo; norm_num [ceiling] at lo
  have hi : ‖x⁻¹‖ ≤ 2*ceiling := by
    rw [norm_inv, inv_le_comm₀ (norm_pos_iff.mpr nz) (by norm_num [ceiling])]
    simpa [one_div] using lo
  refine ⟨nz, hi, ?_⟩
  rw [show x⁻¹-g=x⁻¹*(1-x*g) by field_simp, norm_mul]
  exact mul_le_mul hi he (norm_nonneg _) (by norm_num [ceiling])

private theorem near {m : Model K} (h : Valid m) {u : Row → K}
    (hu : u ∈ parameterBall K) (i : Row) (t : Term) :
    denom m u i t ≠ 0 ∧ ‖(denom m u i t)⁻¹‖ ≤ 2*ceiling ∧
    ‖(denom m u i t)⁻¹-m.g i t‖ ≤ 1/10^28 := by
  have dh := dot_bound (h.slope i t) (coord_le hu)
  have e : ‖1 - denom m u i t * m.g i t‖ ≤ 1/10^37 := calc
    _ = ‖(1-m.d i t*m.g i t) - dot (m.a i t) u * m.g i t‖ := by unfold denom; congr 1; ring
    _ ≤ ‖1-m.d i t*m.g i t‖ + ‖dot (m.a i t) u*m.g i t‖ := norm_sub_le ..
    _ ≤ _ := by
      rw [norm_mul]
      have hm := mul_le_mul dh (h.approx i t) (norm_nonneg _) (by norm_num [ceiling,radius])
      exact (add_le_add (h.inverse i t) hm).trans (by norm_num [ceiling,radius])
  obtain ⟨a,b,c⟩ := reciprocal_cert (h.approx i t) e (by norm_num)
  exact ⟨a,b,c.trans (by norm_num [ceiling])⟩

private theorem secant {m : Model K} (h : Valid m) {u z : Row → K}
    (hu : u ∈ parameterBall K) (hz : z ∈ parameterBall K) (i : Row) (t : Term) :
    ‖((denom m u i t)⁻¹-(denom m z i t)⁻¹) +
        (m.g i t)^2*dot (m.a i t) (u-z)‖ ≤ (1/1000:ℝ)*dist u z := by
  let x := denom m u i t
  let y := denom m z i t
  let g := m.g i t
  obtain ⟨hx,bx,ex⟩ := near h hu i t
  obtain ⟨hy,by',ey⟩ := near h hz i t
  have dd : dot (m.a i t) (u-z) = x-y := by simp [x,y,denom,← dot_sub]
  have fac : (x⁻¹-y⁻¹)+g^2*(x-y)=(g^2-x⁻¹*y⁻¹)*(x-y) := by
    have nx : x ≠ 0 := hx
    have ny : y ≠ 0 := hy
    field_simp
    ring
  have sl : ‖g^2-x⁻¹*y⁻¹‖ ≤ 3*ceiling*(1/10^28) := calc
    _ = ‖g*(g-y⁻¹)+(g-x⁻¹)*y⁻¹‖ := by congr 1; ring
    _ ≤ ‖g*(g-y⁻¹)‖+‖(g-x⁻¹)*y⁻¹‖ := norm_add_le ..
    _ ≤ _ := by
      simp only [norm_mul, norm_sub_rev g]
      have q1 := mul_le_mul (h.approx i t) ey (norm_nonneg _) (by norm_num [ceiling])
      have q2 := mul_le_mul ex by' (norm_nonneg _) (by norm_num)
      change ‖g‖*‖y⁻¹-g‖ + ‖x⁻¹-g‖*‖y⁻¹‖ ≤ _
      linarith
  change ‖(x⁻¹-y⁻¹)+g^2*dot (m.a i t) (u-z)‖ ≤ _
  rw [dd, fac, norm_mul, ← dd]
  have hh := mul_le_mul sl (dot_bound (h.slope i t) (delta_le u z)) (norm_nonneg _) (by norm_num [ceiling])
  linarith [dist_nonneg (x := u) (y := z)]

def step (m : Model K) (u : Row → K) : Row → K := fun i => u i-field m u i

private theorem lipschitz {m : Model K} (h : Valid m) {u z : Row → K}
    (hu : u ∈ parameterBall K) (hz : z ∈ parameterBall K) :
    dist (step m u) (step m z) ≤ (1/2:ℝ)*dist u z := by
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  let err (t : Term) := ((denom m u i t)⁻¹-(denom m z i t)⁻¹) +
    (m.g i t)^2*dot (m.a i t) (u-z)
  have es : ‖∑ t, err t‖ ≤ 7*((1/1000:ℝ)*dist u z) := calc
    _ ≤ ∑ t, ‖err t‖ := norm_sum_le ..
    _ ≤ ∑ _t : Term, (1/1000:ℝ)*dist u z := Finset.sum_le_sum fun t _ => secant h hu hz i t
    _ = _ := by simp [Term]
  let v (j : Row) := (if i=j then (1:K) else 0) - linear m i j
  have main := dot_bound (v:=v) (h.jac i) (delta_le u z)
  have ds : dot v (u-z) = (u i-z i)-dot (m.l i) (u-z) +
      ∑ t, (m.g i t)^2*dot (m.a i t) (u-z) := by
    simp [v,dot,linear,sub_mul,Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum,
      ite_mul,mul_assoc]
    rw [Finset.sum_comm]
    ring
  have eqn : step m u i-step m z i = dot v (u-z) - ∑ t, err t := by
    rw [ds,← dot_sub]
    simp only [step, field, err, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [dist_eq_norm,eqn]
  exact (norm_sub_le ..).trans (by linarith [dist_nonneg (x:=u) (y:=z)])

private theorem initial {m : Model K} (h : Valid m) : dist (step m 0) 0 ≤ radius/2 := by
  apply (dist_pi_le_iff (by norm_num [radius])).2
  intro i
  have err : ‖∑ t, ((m.d i t)⁻¹-m.g i t)‖ ≤ 7*((2*ceiling)*(1/10^100)) := calc
    _ ≤ ∑ t, ‖(m.d i t)⁻¹-m.g i t‖ := norm_sum_le ..
    _ ≤ ∑ _t : Term, (2*ceiling)*(1/10^100) := Finset.sum_le_sum fun t _ =>
      (reciprocal_cert (h.approx i t) (h.inverse i t) (by norm_num)).2.2
    _ = _ := by simp [Term]
  have id : m.b i+∑ t, (m.d i t)⁻¹ =
      (m.b i+∑ t,m.g i t)+(∑ t,((m.d i t)⁻¹-m.g i t)) := by rw [Finset.sum_sub_distrib]; ring
  simp only [step,Pi.zero_apply,zero_sub,dist_zero_right,norm_neg, field, denom, dot,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [id]
  exact (norm_add_le ..).trans (by linarith [h.centre i])

/-- The nonlinear system has a zero in the parameter ball. All denominators
in the model stay nonzero at the certified point. -/
theorem exists_zero [CompleteSpace K] {m : Model K} (h : Valid m) :
    ∃ u ∈ parameterBall K, (∀ i, field m u i=0) ∧ (∀ i t, denom m u i t ≠ 0) := by
  have mem : (0 : Row → K) ∈ parameterBall K := Metric.mem_closedBall_self (by norm_num [radius])
  have maps : Set.MapsTo (step m) (parameterBall K) (parameterBall K) := by
    intro u hu
    have hd : dist u 0 ≤ radius := hu
    show dist (step m u) 0 ≤ radius
    calc
      _ ≤ dist (step m u) (step m 0) + dist (step m 0) 0 := dist_triangle ..
      _ ≤ (1/2:ℝ)*dist u 0 + radius/2 := add_le_add (lipschitz h hu mem) (initial h)
      _ ≤ (1/2:ℝ)*radius + radius/2 := add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) le_rfl
      _ = radius := by ring
  have contract : ContractingWith (1/2 : ℝ≥0)
      (maps.restrict (step m) (parameterBall K) (parameterBall K)) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    simpa only [Subtype.dist_eq,Set.MapsTo.val_restrict_apply,NNReal.coe_div,NNReal.coe_one,
      NNReal.coe_ofNat] using lipschitz h x.property y.property
  obtain ⟨u, hu, fixed, _, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps contract mem (edist_ne_top _ _)
  refine ⟨u,hu,fun i => ?_, fun i t => (near h hu i t).1⟩
  have hh := congrFun fixed.eq i
  exact sub_eq_self.mp hh

end EightVortex.RationalContraction
