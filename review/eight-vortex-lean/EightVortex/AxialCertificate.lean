import EightVortex.AxialInput
import EightVortex.RationalContraction
import EightVortex.ChartIdentities
import Mathlib.Algebra.BigOperators.Fin

/-! Integer certificates for real, ordered roots of the doubled force equations. -/
open scoped BigOperators
namespace EightVortex.Axial
open RationalContraction

set_option exponentiation.threshold 1024

noncomputable section

def model (c : Cert) : Model ℝ where
  b i := (base8 c i : ℝ)/(8*(D:ℝ))
  l i j := (lin8 c i j : ℝ)/(8*(P:ℝ))
  d i t := (diff c i t : ℝ)/(D:ℝ)
  a i t j := (slope c i t j : ℝ)/(P:ℝ)
  g i t := (recip c i t : ℝ)/(D:ℝ)

private theorem val_bound (v : ℤ) {den q m : ℤ} (hden : 0<den) (hq : 0<q)
    (h : |v| *q ≤ m*den) : |(v:ℝ)/(den:ℝ)| ≤ (m:ℝ)/(q:ℝ) := by
  rw [abs_div, abs_of_pos (show 0<(den:ℝ) by exact_mod_cast hden), div_le_div_iff₀ (by exact_mod_cast hden) (by exact_mod_cast hq)]
  exact_mod_cast h

theorem valid_of_arithmetic {c : Cert} (h : Arithmetic c) : Valid (model c) := by
  obtain ⟨hs,hg,hc,hj⟩ := h
  constructor
  · intro i t j
    change |(slope c i t j:ℝ)/(P:ℝ)| ≤ (10:ℝ)^8
    convert val_bound (slope c i t j) (den:=P) (q:=1) (m:=10^8) (by decide) (by decide) (by simpa using hs i t j) using 1 <;> norm_num
  · intro i t
    change |(recip c i t:ℝ)/(D:ℝ)| ≤ (10:ℝ)^8
    convert val_bound (recip c i t) (den:=D) (q:=1) (m:=10^8) (by decide) (by decide) (by simpa using (hg i t).1) using 1 <;> norm_num
  · intro i t
    have hh := val_bound (D^2 - diff c i t*recip c i t) (den:=D^2) (q:=10^100) (m:=1)
      (by decide) (by decide) (by simpa using (hg i t).2)
    simp only [model, Real.norm_eq_abs]
    convert hh using 1
    · congr 1; push_cast; field_simp [D]
    · norm_num
  · intro i
    have hh := val_bound (centreResidual c i) (den:=8*D) (q:=10^60) (m:=1)
      (by decide) (by decide) (by simpa using hc i)
    simp only [model, Real.norm_eq_abs, ← Finset.sum_div]
    convert hh using 1
    · congr 1; simp only [centreResidual, Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_sum]; field_simp [D] <;> ring
    · norm_num
  · intro i j
    have hh := val_bound (jacResidual c i j) (den:=8*P*D^2) (q:=1000) (m:=1)
      (by decide) (by decide) (by simpa using hj i j)
    have sum : (∑ t, ((recip c i t:ℝ)/(D:ℝ))^2*((slope c i t j:ℝ)/(P:ℝ))) =
        ((∑ t, (recip c i t)^2*slope c i t j:ℤ):ℝ)/((D:ℝ)^2*(P:ℝ)) := by
      push_cast
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro t _; ring
    simp only [model, linear, Real.norm_eq_abs,sum]
    convert hh using 1
    · congr 1; simp only [jacResidual,Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_pow,Int.cast_ofNat]
      split_ifs <;> push_cast <;> field_simp [D,P] <;> ring
    · norm_num

end
end EightVortex.Axial
