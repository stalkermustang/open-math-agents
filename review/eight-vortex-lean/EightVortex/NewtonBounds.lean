import EightVortex.NewtonData
import EightVortex.Gauge
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field

/-! Interpret the integer certificates as rigorous bounds on real and complex data. -/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace EightVortex.Newton

def embed : GaussianPair →+ ℂ where
  toFun p := ⟨p.1, p.2⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' x y := by apply Complex.ext <;> simp

@[simp] theorem embed_gmul (u v) : embed (gmul u v) = embed u * embed v := by
  apply Complex.ext <;> simp [embed, gmul, Complex.mul_re, Complex.mul_im]
@[simp] theorem embed_gconj (u) : embed (gconj u) = conj (embed u) := by
  apply Complex.ext <;> simp [embed, gconj]
@[simp] theorem embed_gscale (d u) : embed (gscale d u) = (d:ℂ)*embed u := by
  apply Complex.ext <;> simp [embed, gscale, Complex.mul_re, Complex.mul_im]
@[simp] theorem component_embed (b p) : component b (embed p) = ((part b p : ℤ):ℝ) := by
  cases b <;> rfl
theorem component_quotient (b : Bool) (p : GaussianPair) (d : ℤ) :
    component b (embed p / (d:ℂ)) = ((part b p : ℤ):ℝ)/(d:ℝ) := by
  rw [← Complex.ofReal_intCast]
  cases b <;> simp [component, embed, part]
theorem embed_norm_le (p : GaussianPair) : ‖embed p‖ ≤ ((|p.1|+|p.2| : ℤ):ℝ) := by
  simpa [embed] using Complex.norm_le_abs_re_add_abs_im (embed p)

def C (k : Fin 19) (i : Label) := embed (Seeds.point k i) / (Seeds.scale : ℂ)
def G (k : Fin 19) (i j : Label) := embed (gi k i j) / (gDen:ℂ)
def A (k : Fin 19) (i : Label) (t : Coord) := embed (ac k i t) / (aDen:ℂ)
def J (k : Fin 19) (i : Label) (t : Coord) :=
  -(A k i t) - ∑ j, (G k i j)^2 * conj (A k i t - A k j t)
def jac (k : Fin 19) (v t : Coord) :=
  if v = gauge then component true (A k 7 t) else component v.2 (J k v.1 t)

theorem component_A (k : Fin 19) (v t : Coord) : component v.2 (A k v.1 t) =
    (ai k v t : ℝ) / (aDen:ℝ) := by
  rw [A, component_quotient]
  rcases v with ⟨i, b⟩
  cases b <;> rfl

theorem A_row (k : Fin 19) (v : Coord) : ∑ t, |component v.2 (A k v.1 t)| ≤ 1000 := by
  simp_rw [component_A, abs_div, abs_of_pos (by norm_num [aDen] : (0:ℝ) < aDen),
    ← Int.cast_abs, ← Finset.sum_div, ← Int.cast_sum]
  rw [div_le_iff₀ (by norm_num [aDen] : (0:ℝ) < aDen)]
  exact_mod_cast row_norm k v

theorem G_small (k : Fin 19) (i j : Label) : ‖G k i j‖ ≤ 2 := by
  rw [G, norm_div, Complex.norm_intCast, abs_of_pos (by norm_num [gDen] : (0:ℝ) < gDen),
    div_le_iff₀ (by norm_num [gDen] : (0:ℝ) < gDen)]
  exact (embed_norm_le _).trans (by exact_mod_cast inverse_small k i j)

theorem G_diag (k : Fin 19) (i : Label) : G k i i = 0 := by
  rw [G, inverse_diag_zero, show embed (0,0) = 0 from map_zero embed, zero_div]

private theorem residual_identity (k : Fin 19) (i j : Label) :
    1-conj (C k i-C k j)*G k i j =
    embed (invResidual k i j) / ((Seeds.scale:ℂ)*(gDen:ℂ)) := by
  have emb : embed (Seeds.scale*gDen, 0) = (Seeds.scale:ℂ)*(gDen:ℂ) := by
    apply Complex.ext <;> norm_num [embed, Seeds.scale, gDen]
  simp only [C, G, invResidual, delta, map_sub, embed_gmul, embed_gconj, emb, map_div₀,
    map_intCast]
  field_simp [gDen, Seeds.scale]

theorem G_accurate (k : Fin 19) {i j : Label} (hn : i ≠ j) :
    ‖1-conj (C k i-C k j)*G k i j‖ ≤ 1/1000000000000000000 := by
  have h : ((|(invResidual k i j).1|+|(invResidual k i j).2| : ℤ):ℝ)*1000000000000000000
      ≤ (Seeds.scale : ℝ)*(gDen : ℝ) := by exact_mod_cast inverse_accurate k i j hn
  rw [residual_identity, norm_div, norm_mul, Complex.norm_intCast, Complex.norm_intCast]
  rw [abs_of_pos (by norm_num [Seeds.scale] : (0:ℝ) < Seeds.scale),
    abs_of_pos (by norm_num [gDen] : (0:ℝ) < gDen),
    div_le_iff₀ (by norm_num [Seeds.scale, gDen] : 0 < (Seeds.scale:ℝ)*(gDen:ℝ))]
  linarith [embed_norm_le (invResidual k i j)]

theorem C_error (k : Fin 19) (v : Coord) :
    |component v.2 ((∑ j, G k v.1 j) - C k v.1)| ≤ 1/10000000000000 := by
  have ident (i : Label) : (∑ j, G k i j)- C k i =
      embed (centreResidual k i) / ((Seeds.scale*gDen : ℤ):ℂ) := by
    simp only [G, C, centreResidual, map_sub, embed_gscale, map_sum, Int.cast_mul,
      ← Finset.sum_div]
    field_simp [Seeds.scale, gDen]
  rw [ident, component_quotient, abs_div, abs_of_pos (by norm_num [Seeds.scale,gDen] :
    0 < ((Seeds.scale*gDen : ℤ):ℝ)), div_le_iff₀ (by norm_num [Seeds.scale,gDen] :
    0 < ((Seeds.scale*gDen : ℤ):ℝ))]
  have hh : |((part v.2 (centreResidual k v.1):ℤ):ℝ)| * 10000000000000 ≤
    ((Seeds.scale*gDen : ℤ):ℝ) := by exact_mod_cast center_accurate k v
  linarith

private theorem J_as_quotient (k : Fin 19) (i : Label) (t : Coord) :
    J k i t = embed (jacColumn k i t) / ((gDen^2*aDen : ℤ):ℂ) := by
  simp only [J, jacColumn, map_sub, map_neg, map_sum, embed_gscale, embed_gmul, embed_gconj,
    G, A, map_div₀, map_intCast, Int.cast_mul, Int.cast_pow, sub_div, Finset.sum_div, neg_div]
  congr 1
  · field_simp [gDen, aDen]
  · apply Finset.sum_congr rfl
    intro j _
    field_simp [gDen, aDen]

private theorem jac_as_quotient (k : Fin 19) (v t : Coord) :
    jac k v t = (jacEntry k v t : ℝ) / ((gDen^2*aDen : ℤ):ℝ) := by
  by_cases h : v = gauge
  · subst v
    change (if gauge = gauge then component true (A k 7 t) else _) = _
    rw [if_pos rfl]
    change component gauge.2 (A k gauge.1 t) = _
    rw [component_A]
    simp [jacEntry]
    field_simp [gDen, aDen]
  · simp only [jac, jacEntry, if_neg h, J_as_quotient, component_quotient]

theorem jac_close (k : Fin 19) (v t : Coord) :
    |(if v = t then 1 else 0) - jac k v t| ≤ (1:ℝ)/1000 := by
  have den : (0:ℝ) < ((gDen^2*aDen : ℤ):ℝ) := by norm_num [gDen,aDen]
  have ident : (if v=t then 1 else 0) - jac k v t =
      (jacError k v t : ℝ) / ((gDen^2*aDen : ℤ):ℝ) := by
    rw [jac_as_quotient]
    by_cases h : v=t <;> simp [jacError, h, sub_div, neg_div, gDen, aDen]
  rw [ident, abs_div, abs_of_pos den, div_le_iff₀ den]
  have hh : |(jacError k v t : ℝ)| * 1000 ≤ ((gDen^2*aDen : ℤ):ℝ) := by
    exact_mod_cast jac_accurate k v t
  linarith

end EightVortex.Newton
