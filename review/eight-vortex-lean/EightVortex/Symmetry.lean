import EightVortex.LocalRoots
import EightVortex.OrbitData

/-! Certified necessary conditions on full symmetries of any root in a seed box. -/

noncomputable section
open scoped BigOperators ComplexConjugate
namespace EightVortex.Orbits
open EightVortex.Newton

theorem orient_norm (e : Bool) (u : ℂ) : ‖orient e u‖ = ‖u‖ := by
  cases e <;> simp [orient]
theorem orient_scaled (e : Bool) (u : ℂ) :
    orient e ((Seeds.scale:ℂ)*u) = (Seeds.scale:ℂ)*orient e u := by
  cases e <;> simp [orient]
theorem embed_oriented (e : Bool) (p : GaussianPair) : embed (oriented e p) = orient e (embed p) := by
  cases e <;> simp [oriented, orient]

theorem unit_relabel {z : Positions} (hz : UnitEquilibrium z) (e : Bool) (σ : Equiv.Perm Label) :
    UnitEquilibrium (fun i => orient e (z (σ i))) := by
  refine ⟨fun i j h => σ.injective (hz.1 (by simpa using congrArg (orient e) h)), ?_, ?_⟩
  · rw [centre_orient, hz.2.1, orient_zero]
  · intro i
    calc
      _ = orient e (force z (σ i)) := by
        simp only [force_reciprocal]
        cases e
        · exact Equiv.sum_comp σ (fun j => (conj (z (σ i)-z j))⁻¹)
        · simp [orient, map_sub, map_sum, map_inv₀]
          exact Equiv.sum_comp σ (fun j => (z (σ i) - z j)⁻¹)
      _ = _ := congrArg (orient e) (hz.2.2 (σ i))

private def Z (z : Positions) (i : Label) : ℂ := (Seeds.scale:ℂ)*z i
private def P (k : Fin 19) (i : Label) := embed (Seeds.point k i)

private theorem scaled_close {k z} (hz : Seeds.InBox k z) (i : Label) :
    ‖Z z i-P k i‖ ≤ 2*(Seeds.radius:ℝ) := by
  apply (Complex.norm_le_abs_re_add_abs_im _).trans
  simp [Z, P, embed, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  linarith [(hz i).1, (hz i).2]

private theorem seed_norm (k : Fin 19) (i : Label) : ‖P k i‖ ≤ 8*(Seeds.scale:ℝ) :=
  (embed_norm_le _).trans (by exact_mod_cast seed_magnitudes k i)

private theorem product_error {p q z w : ℂ}
    (hp : ‖p‖ ≤ 8*(Seeds.scale:ℝ)) (hq : ‖q‖ ≤ 8*(Seeds.scale:ℝ))
    (hz : ‖z-p‖ ≤ 2*(Seeds.radius:ℝ)) (hw : ‖w-q‖ ≤ 2*(Seeds.radius:ℝ)) :
    ‖p*q-z*w‖ ≤ 34*(Seeds.scale:ℝ)*(Seeds.radius:ℝ) := by
  have scale_pos : (0:ℝ) ≤ Seeds.scale := by norm_num [Seeds.scale]
  have radius_pos : (0:ℝ) ≤ Seeds.radius := by norm_num [Seeds.radius]
  have bound_z : ‖z‖ ≤ 9*(Seeds.scale:ℝ) := by
    have h := norm_add_le (z-p) p
    rw [sub_add_cancel] at h
    norm_num [Seeds.scale, Seeds.radius] at *
    linarith
  have a := mul_le_mul hz hq (norm_nonneg _) (by positivity : 0 ≤ 2*(Seeds.radius:ℝ))
  have b := mul_le_mul bound_z hw (norm_nonneg _) (by positivity : 0 ≤ 9*(Seeds.scale:ℝ))
  calc
    _ = ‖(p-z)*q+z*(q-w)‖ := by congr 1; ring
    _ ≤ ‖(p-z)*q‖+‖z*(q-w)‖ := norm_add_le ..
    _ ≤ _ := by rw [norm_mul, norm_mul, norm_sub_rev p z, norm_sub_rev q w]; linarith

private theorem close_of_norm {p q : GaussianPair}
    (h : ‖embed p-embed q‖ ≤ 100*(Seeds.scale:ℝ)*(Seeds.radius:ℝ)) : close p q := by
  have xr := (Complex.abs_re_le_norm _).trans h
  have yi := (Complex.abs_im_le_norm _).trans h
  change |(p.1:ℝ)-(q.1:ℝ)| ≤ _ at xr
  change |(p.2:ℝ)-(q.2:ℝ)| ≤ _ at yi
  exact ⟨by exact_mod_cast xr, by exact_mod_cast yi⟩

theorem symmetry_anchor {k : Fin 19} {z : Positions} (hz : UnitEquilibrium z) (bz : Seeds.InBox k z)
    (π : Equiv.Perm Label) (e : Bool) (a : ℂ) (hs : ∀ i, z (π i) = a * orient e (z i)) :
    possible k (e, π 7) := by
  have inert : (∑ i, Complex.normSq (z i)) = 28 := by simpa [inertia, hz.2.1] using hz.inertia_eq
  have mult : Complex.normSq a = 1 := by
    have ht := Equiv.sum_comp π (fun i => Complex.normSq (z i))
    simp_rw [hs, Complex.normSq_mul, normSq_orient, ← Finset.mul_sum, inert] at ht
    linarith
  have unit : ‖a‖ = 1 := by
    rw [Complex.normSq_eq_norm_sq] at mult
    nlinarith [norm_nonneg a]
  have scaled (i : Label) : Z z (π i) = a * orient e (Z z i) := by
    unfold Z
    rw [hs, orient_scaled]
    ring
  have equal_norm : ‖Z z (π 7)‖ = ‖Z z 7‖ := by rw [scaled, norm_mul, unit, one_mul, orient_norm]
  have oriented_close (i : Label) : ‖orient e (Z z i) - orient e (P k i)‖ ≤ 2*(Seeds.radius:ℝ) := by
    rw [← orient_sub, orient_norm]; exact scaled_close bz i
  constructor
  · have h7 : 3*(Seeds.scale:ℝ)+2*(Seeds.radius:ℝ) ≤ 2*((Seeds.point k 7).1:ℝ) := by
      exact_mod_cast anchor_large k
    have hb := (abs_le.mp (bz 7).1).1
    have h7r : (Seeds.scale:ℝ)*(z 7).re ≤ ‖Z z 7‖ := calc
      _ = (Z z 7).re := by simp [Z, Complex.mul_re]
      _ ≤ _ := Complex.re_le_norm _
    have hmag := embed_norm_le (Seeds.point k (π 7))
    have ht := norm_add_le (Z z (π 7)-P k (π 7)) (P k (π 7))
    rw [sub_add_cancel, equal_norm] at ht
    have hd := scaled_close bz (π 7)
    change ‖P k (π 7)‖ ≤ _ at hmag
    have hn : (Seeds.scale:ℝ) ≤ ((|(Seeds.point k (π 7)).1| + |(Seeds.point k (π 7)).2| : ℤ):ℝ) := by
      norm_num [Seeds.scale, Seeds.radius] at *
      linarith
    exact_mod_cast hn
  · intro i
    refine ⟨π i, close_of_norm ?_⟩
    simp only [embed_gmul, embed_oriented]
    change ‖P k (π 7)*orient e (P k i) - orient e (P k 7)*P k (π i)‖ ≤ _
    have h1 := product_error (seed_norm k (π 7)) (by rw [orient_norm]; exact seed_norm k i)
      (scaled_close bz (π 7)) (oriented_close i)
    have h2 := product_error (by rw [orient_norm]; exact seed_norm k 7) (seed_norm k (π i))
      (oriented_close 7) (scaled_close bz (π i))
    have ident : Z z (π 7)*orient e (Z z i) = orient e (Z z 7)*Z z (π i) := by
      rw [scaled, scaled]; ring
    rw [ident] at h1
    have tri := norm_sub_le (P k (π 7)*orient e (P k i) - orient e (Z z 7)*Z z (π i))
      (orient e (P k 7)*P k (π i)-orient e (Z z 7)*Z z (π i))
    rw [sub_sub_sub_cancel_right] at tri
    norm_num [Seeds.scale, Seeds.radius] at *
    linarith

end EightVortex.Orbits
