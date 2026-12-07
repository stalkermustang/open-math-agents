import EightVortex.Counting
import EightVortex.Normalization

/-! The normalized holomorphic chart used by the global counting argument. -/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace EightVortex.Chart

def f (x : Positions) (i : Label) := ∑ j, (x i-x j)⁻¹

theorem conjugate_force (x : Positions) (i : Label) : conj (f x i) = force x i := by
  simp [f, force_reciprocal, map_sum, map_inv₀]

theorem f_affine (x : Positions) (a b : ℂ) (i : Label) :
    f (fun j => a*x j+b) i = a⁻¹*f x i := by
  unfold f
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show a*x i+b-(a*x j+b) = a*(x i-x j) by ring, mul_inv]

theorem balanced_double {x : Positions} (hx : IsEquilibrium x) :
    Function.Injective (f x) ∧ ∀ i, f (f x) i = x i-centre x := by
  obtain ⟨inj, r, h⟩ := hx
  have hr : (r:ℂ) ≠ 0 := by exact_mod_cast (rate_pos inj h).ne'
  have fx (i : Label) : f x i = (r:ℂ)*conj (x i-centre x) := by
    have hh := congrArg (starRingEnd ℂ) ((conjugate_force x i).trans (h i))
    simpa using hh
  refine ⟨fun i j eqn => inj ?_, fun i => ?_⟩
  · rw [fx i, fx j] at eqn
    have h0 := mul_left_cancel₀ hr eqn
    have h1 : x i - centre x = x j - centre x := by simpa using congrArg (starRingEnd ℂ) h0
    exact sub_left_inj.mp h1
  · have repr : f x = fun j => (r:ℂ)*conj (x j) + (-(r:ℂ)*conj (centre x)) := by
      funext j
      rw [fx, map_sub]
      ring
    calc
      f (f x) i = (r:ℂ)⁻¹ * f (fun j => conj (x j)) i := by rw [repr, f_affine]
      _ = (r:ℂ)⁻¹ * force x i := by simp [f, force_reciprocal, map_sub]
      _ = _ := by rw [h]; field_simp

def gap (x : Positions) := x 7-x 0
def anchor (x : Positions) : Positions := fun i => (x i - x 0) / gap x

theorem gap_ne {x : Positions} (h : Function.Injective x) : gap x ≠ 0 :=
  sub_ne_zero.mpr (h.ne (by decide))

theorem anchor_affine (x : Positions) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    anchor (fun j => a*x j+b) = anchor x := by
  funext i
  unfold anchor gap
  rw [show a*x i+b-(a*x 0+b)=a*(x i-x 0) by ring,
      show a*x 7+b-(a*x 0+b)=a*(x 7-x 0) by ring, mul_div_mul_left _ _ ha]

theorem equivalent_of_anchor {x y : Equilibrium} (h : anchor x.val = anchor y.val) :
    LabelEquivalent x y := by
  have hx := gap_ne x.property.1
  have hy := gap_ne y.property.1
  let a := gap y.val / gap x.val
  refine ⟨a, y.val 0-a*x.val 0, div_ne_zero hy hx, fun i => ?_⟩
  have hi := congrFun h i
  change (x.val i-x.val 0)/gap x.val = (y.val i-y.val 0)/gap y.val at hi
  dsimp [a]
  field_simp at hi ⊢
  linear_combination -hi

theorem affine_equilibrium {x : Positions} (hx : IsEquilibrium x) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsEquilibrium (fun j => a*x j+b) := by
  obtain ⟨inj, r, h⟩ := hx
  have hc : conj a ≠ 0 := by simpa using ha
  refine ⟨fun i j hh => inj (mul_left_cancel₀ ha (add_right_cancel hh)), r/Complex.normSq a,
    fun i => ?_⟩
  rw [force_affine, centre_affine, h i, Complex.ofReal_div, Complex.normSq_eq_conj_mul_self]
  field_simp
  ring

theorem anchor_equilibrium {x : Positions} (hx : IsEquilibrium x) : IsEquilibrium (anchor x) := by
  have repr : anchor x = fun j => (gap x)⁻¹*x j + (-(gap x)⁻¹*x 0) := by
    funext j; simp only [anchor, div_eq_mul_inv]; ring
  rw [repr]
  exact affine_equilibrium hx (inv_ne_zero (gap_ne hx.1)) _

/-- The pole-free anchored zero set. Both sets of complex differences are nonzero.
The holomorphic formula has no reality constraint. -/
def IsComplexRoot (s : Positions) : Prop :=
  s 0 = 0 ∧ s 7 = 1 ∧ Function.Injective s ∧ Function.Injective (f s) ∧
  ∀ i, f (f s) i = s i-centre s
abbrev ComplexRoot := {s : Positions // IsComplexRoot s}
abbrev PhysicalRoot := {s : ComplexRoot // IsEquilibrium s.val}
abbrev NonphysicalRoot := {s : ComplexRoot // ¬ IsEquilibrium s.val}

private def toRoot (x : Equilibrium) : PhysicalRoot := by
  have hh := anchor_equilibrium x.property
  have hgap := gap_ne x.property.1
  refine ⟨⟨anchor x.val, ?_, ?_, hh.1, balanced_double hh⟩, hh⟩
  · simp [anchor]
  · exact div_self hgap

private def fromQuotient : Labelled → PhysicalRoot := Quotient.lift toRoot (by
  rintro x y ⟨a, b, ha, h⟩
  apply Subtype.ext
  apply Subtype.ext
  change anchor x.val = anchor y.val
  rw [funext h, anchor_affine _ ha])

/-- Every labeled physical class gives precisely one physical root in the chart.
Its inverse simply reads the eight chart coordinates as an equilibrium. -/
def physicalEquiv : Labelled ≃ PhysicalRoot where
  toFun := fromQuotient
  invFun s := Quotient.mk labelledSetoid ⟨s.val.val, s.property⟩
  left_inv := by
    intro l
    induction l using Quotient.inductionOn with
    | _ x =>
      apply Quotient.sound (s := labelledSetoid)
      apply equivalent_of_anchor
      change anchor (anchor x.val) = anchor x.val
      have hgap := gap_ne x.property.1
      have h0 : anchor x.val 0 = 0 := by simp [anchor]
      have h7 : anchor x.val 7 = 1 := div_self hgap
      funext i
      change (anchor x.val i-anchor x.val 0)/(anchor x.val 7-anchor x.val 0) = _
      rw [h0, h7, sub_zero, sub_zero, div_one]
  right_inv := by
    intro s
    apply Subtype.ext
    apply Subtype.ext
    change anchor s.val.val = s.val.val
    funext i
    simp [anchor, gap, s.val.property.1, s.val.property.2.1]

/-- A physical root necessarily passes the conjugate-coordinate proportionality
test used to exclude nonphysical complex candidates in the computation. -/
theorem physical_proportional (s : PhysicalRoot) (i : Label) :
    f s.val.val i - f s.val.val 0 = (f s.val.val 7 - f s.val.val 0)*conj (s.val.val i) := by
  obtain ⟨_, r, h⟩ := s.property
  have hh (j : Label) : f s.val.val j = (r:ℂ)*conj (s.val.val j-centre s.val.val) := by
    simpa using congrArg (starRingEnd ℂ) ((conjugate_force _ j).trans (h j))
  simp only [hh, map_sub, s.val.property.1, s.val.property.2.1, map_zero, map_one]
  ring

end EightVortex.Chart
