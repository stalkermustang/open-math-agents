import EightVortex.Gauge
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity

/-! Explicit, derivative-free estimates for the reciprocal force on a complex disk. -/

noncomputable section
open scoped ComplexConjugate
namespace EightVortex.Newton

def response (d : ℂ) := (conj d)⁻¹

/-- A small residual in the product with the candidate reciprocal excludes a
collision and gives an absolute error bound for the exact reciprocal. -/
theorem reciprocal_error {d g : ℂ} {ε : ℝ} (hg : ‖g‖ ≤ 2)
    (he : ‖1-conj d*g‖ ≤ ε) (hε : ε ≤ 1/2) :
    d ≠ 0 ∧ ‖response d‖ ≤ 4 ∧ ‖response d-g‖ ≤ 4*ε := by
  have tri := norm_sub_le (1-conj d*g) (-(conj d*g))
  have tri' : (1:ℝ) ≤ ‖1-conj d*g‖ + ‖d‖*‖g‖ := by
    simpa [sub_neg_eq_add, norm_mul, Complex.norm_conj] using tri
  have prod_le := mul_le_mul_of_nonneg_left hg (norm_nonneg d)
  have hd : (1:ℝ)/4 ≤ ‖d‖ := by linarith
  have hn : d ≠ 0 := fun h => by rw [h, norm_zero] at hd; norm_num at hd
  have hn' : conj d ≠ 0 := by simpa using hn
  have hr : ‖response d‖ ≤ 4 := by
    rw [response, norm_inv, Complex.norm_conj, inv_le_comm₀ (norm_pos_iff.mpr hn) (by norm_num)]
    norm_num at *
    exact hd
  refine ⟨hn, hr, ?_⟩
  have hfac : response d-g = response d*(1-conj d*g) := by
    unfold response
    field_simp
  rw [hfac, norm_mul]
  exact mul_le_mul hr he (norm_nonneg _) (by norm_num)

theorem reciprocal_product_near {c x g : ℂ} (hg : ‖g‖ ≤ 2)
    (hc : ‖1-conj c*g‖ ≤ 1/1000000000000000000)
    (hx : ‖x-c‖ ≤ 4/1000000000) :
    x ≠ 0 ∧ ‖response x‖ ≤ 4 ∧ ‖response x-g‖ ≤ 40/1000000000 := by
  have bound : ‖1-conj x*g‖ ≤ (10:ℝ)/1000000000 := calc
    _ = ‖(1-conj c*g) + conj (c-x)*g‖ := by rw [map_sub]; congr 1; ring
    _ ≤ ‖1-conj c*g‖ + ‖conj (c-x)*g‖ := norm_add_le .. 
    _ ≤ _ := by
      rw [norm_mul, Complex.norm_conj, norm_sub_rev c x]
      have q := mul_le_mul hx hg (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 4/1000000000)
      linarith
  obtain ⟨hn, hh, err⟩ := reciprocal_error hg bound (by norm_num)
  exact ⟨hn, hh, by linarith⟩

/-- Secant error around the proposed real-linear map h ↦ -g² conj(h).
The estimate is uniform in two independent points of the box. -/
theorem reciprocal_secant {x y g : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) (hg : ‖g‖ ≤ 2)
    (hy' : ‖response y‖ ≤ 4) (ex : ‖response x-g‖ ≤ 40/1000000000)
    (ey : ‖response y-g‖ ≤ 40/1000000000) :
    ‖(response x-response y) + g^2*conj (x-y)‖ ≤ (240/1000000000:ℝ)*‖x-y‖ := by
  have hx' : conj x ≠ 0 := by simpa using hx
  have hy'' : conj y ≠ 0 := by simpa using hy
  have factor : (response x-response y)+g^2*conj (x-y) =
      (g^2-response x*response y)*conj (x-y) := by
    simp only [response, map_sub]
    field_simp
    ring
  have slope : ‖g^2-response x*response y‖ ≤ (240:ℝ)/1000000000 := calc
    _ = ‖g*(g-response y)+(g-response x)*response y‖ := by congr 1; ring
    _ ≤ ‖g*(g-response y)‖ + ‖(g-response x)*response y‖ := norm_add_le ..
    _ ≤ _ := by
      simp only [norm_mul, norm_sub_rev g]
      have q1 := mul_le_mul hg ey (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 2)
      have q2 := mul_le_mul ex hy' (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 40/1000000000)
      linarith
  rw [factor, norm_mul, Complex.norm_conj]
  exact mul_le_mul_of_nonneg_right slope (norm_nonneg _)

end EightVortex.Newton
