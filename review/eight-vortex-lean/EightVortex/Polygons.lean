import EightVortex.Normalization
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Data.Fintype.BigOperators

/-! Two exact equilibria, using finite symmetry groups instead of numerical seeds. -/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace EightVortex

abbrev Vertices (n : ℕ) := rootsOfUnity n ℂ

def vertex {n : ℕ} (u : Vertices n) : ℂ := (u.val : ℂ)

private theorem vertex_injective (n : ℕ) : Function.Injective (@vertex n) :=
  fun _ _ h => Subtype.ext (Units.val_injective h)

@[simp] private theorem vertex_one (n : ℕ) : vertex (1 : Vertices n) = 1 := rfl
@[simp] private theorem vertex_mul {n} (u v : Vertices n) :
    vertex (u*v) = vertex u * vertex v := rfl
@[simp] private theorem vertex_ne_zero {n} (u : Vertices n) : vertex u ≠ 0 := u.val.ne_zero
@[simp] private theorem vertex_inv {n} (u : Vertices n) : vertex u⁻¹ = (vertex u)⁻¹ :=
  Units.val_inv_eq_inv_val _
private theorem conj_vertex {n} [NeZero n] (u : Vertices n) :
    conj (vertex u) = vertex u⁻¹ := Complex.conj_rootsOfUnity u.property

private noncomputable instance verticesFintype (n : ℕ) [NeZero n] : Fintype (Vertices n) :=
  Fintype.ofFinite _

private theorem vertices_card (n : ℕ) [NeZero n] : Fintype.card (Vertices n) = n := by
  rw [← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity]

private theorem vertex_sum (n : ℕ) [NeZero n] (hn : 1 < n) :
    ∑ u : Vertices n, vertex u = 0 := by
  have : Nontrivial (Vertices n) := Fintype.one_lt_card_iff_nontrivial.mp (by
    rw [vertices_card]; exact hn)
  obtain ⟨a, ha⟩ := exists_ne (1 : Vertices n)
  have hne : vertex a ≠ 1 := fun h => ha (vertex_injective n (h.trans (vertex_one n).symm))
  have h := Equiv.sum_comp (Equiv.mulLeft a) vertex
  change (∑ u : Vertices n, vertex (a*u)) = _ at h
  simp only [vertex_mul, ← Finset.mul_sum] at h
  apply (mul_eq_zero.mp (show (vertex a-1) * (∑ u : Vertices n, vertex u) = 0 by
    rw [sub_mul, one_mul, h, sub_self])).resolve_left (sub_ne_zero.mpr hne)

private def response (w : ℂ) := (conj w)⁻¹
private def ringForceAtOne (n : ℕ) [NeZero n] : ℂ :=
  ∑ u : Vertices n, response (1-vertex u)

private theorem real_ringForce (n : ℕ) [NeZero n] :
    ((ringForceAtOne n).re : ℂ) = ringForceAtOne n := by
  apply Complex.conj_eq_iff_re.mp
  unfold ringForceAtOne
  rw [map_sum]
  calc
    _ = ∑ u : Vertices n, response (1-vertex u⁻¹) := by
      apply Finset.sum_congr rfl
      intro u _
      simp [response, map_sub, map_inv₀, conj_vertex]
    _ = _ := Equiv.sum_comp (Equiv.inv (Vertices n)) (fun u => response (1-vertex u))

private theorem ring_force {n} [NeZero n] (i : Vertices n) :
    (∑ j : Vertices n, response (vertex i - vertex j)) = ringForceAtOne n * vertex i := by
  rw [← Equiv.sum_comp (Equiv.mulLeft i) (fun j : Vertices n => response (vertex i - vertex j))]
  change (∑ j : Vertices n, response (vertex i - vertex (i*j))) = _
  simp only [vertex_mul, ← mul_one_sub, response, map_mul, mul_inv, conj_vertex, vertex_inv,
    inv_inv, ← Finset.mul_sum]
  exact mul_comm _ _

private def ringIndex (n : ℕ) [NeZero n] : Fin n ≃ Vertices n :=
  (Fintype.equivFinOfCardEq (vertices_card n)).symm

def octagon : Positions := fun i => vertex (ringIndex 8 i)

theorem octagon_centre : centre octagon = 0 := by
  change (∑ i : Label, vertex (ringIndex 8 i)) / 8 = 0
  rw [(ringIndex 8).sum_comp, vertex_sum 8 (by decide), zero_div]

theorem octagon_equilibrium : IsEquilibrium octagon := by
  refine ⟨(vertex_injective 8).comp (ringIndex 8).injective, (ringForceAtOne 8).re, ?_⟩
  intro i
  rw [force_reciprocal, octagon_centre, sub_zero, real_ringForce]
  change (∑ j, response (vertex (ringIndex 8 i) - vertex (ringIndex 8 j))) = _
  rw [(ringIndex 8).sum_comp (fun j => response (vertex (ringIndex 8 i) - vertex j))]
  exact ring_force _

private def withCentre : Option (Vertices 7) → ℂ
  | none => 0
  | some u => vertex u

private def heptagonIndex : Label ≃ Option (Vertices 7) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_option, vertices_card])).symm

def centredHeptagon : Positions := fun i => withCentre (heptagonIndex i)

theorem heptagon_centre : centre centredHeptagon = 0 := by
  change (∑ i, withCentre (heptagonIndex i)) / 8 = 0
  rw [heptagonIndex.sum_comp, Fintype.sum_option]
  simp [withCentre, vertex_sum 7 (by decide)]

theorem heptagon_equilibrium : IsEquilibrium centredHeptagon := by
  have hinj : Function.Injective withCentre := by
    rintro (_ | u) (_ | v) h
    · rfl
    · exact False.elim (vertex_ne_zero v h.symm)
    · exact False.elim (vertex_ne_zero u h)
    · exact congrArg some (vertex_injective 7 h)
  refine ⟨hinj.comp heptagonIndex.injective, (ringForceAtOne 7).re + 1, ?_⟩
  intro i
  rw [force_reciprocal, heptagon_centre, sub_zero, Complex.ofReal_add, real_ringForce,
    Complex.ofReal_one]
  change (∑ j, response (withCentre (heptagonIndex i) - withCentre (heptagonIndex j))) = _
  rw [heptagonIndex.sum_comp (fun j => response (withCentre (heptagonIndex i) - withCentre j)),
    Fintype.sum_option]
  change _ = _ * withCentre (heptagonIndex i)
  cases heptagonIndex i with
  | none => simp [withCentre, response, conj_vertex, vertex_sum 7 (by decide)]
  | some u =>
    change response (vertex u-0) + (∑ j, response (vertex u - vertex j)) = _
    rw [ring_force]
    simp [withCentre, response, conj_vertex, add_mul, add_comm]

def HasCentralVortex (z : Positions) : Prop := ∃ i, z i = centre z

theorem centralVortex_of_similar {z w : Positions} (h : Similar z w) :
    HasCentralVortex z → HasCentralVortex w := by
  obtain ⟨σ, a, b, e, _, h⟩ := h
  obtain rfl : w = fun i => a * orient e (z (σ i)) + b := funext h
  rintro ⟨i, hi⟩
  refine ⟨σ.symm i, ?_⟩
  rw [centre_affine, centre_orient]
  simp [hi]

theorem heptagon_not_similar_octagon : ¬ Similar centredHeptagon octagon := by
  intro eq
  have hc : HasCentralVortex centredHeptagon := by
    refine ⟨heptagonIndex.symm none, ?_⟩
    simp [centredHeptagon, heptagon_centre, withCentre]
  obtain ⟨i, hi⟩ := centralVortex_of_similar eq hc
  rw [octagon_centre] at hi
  exact vertex_ne_zero _ hi

/-- An unconditional lower bound, expressed without assuming that all shapes form a finite set. -/
theorem two_distinct_shapes : ∃ a b : Shape, a ≠ b :=
  ⟨Quotient.mk shapeSetoid ⟨centredHeptagon, heptagon_equilibrium⟩,
    Quotient.mk shapeSetoid ⟨octagon, octagon_equilibrium⟩,
    fun h => heptagon_not_similar_octagon (Quotient.exact h)⟩

end EightVortex
