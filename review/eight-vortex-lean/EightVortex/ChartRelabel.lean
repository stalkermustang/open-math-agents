import EightVortex.ChartIdentities

/-! Direct similarities and relabeling on the full complex root set. -/
noncomputable section
open scoped BigOperators
namespace EightVortex.Chart

def relabel (s : Positions) (σ : Equiv.Perm Label) : Positions := fun i => s (σ i)

theorem f_relabel (s : Positions) (σ : Equiv.Perm Label) :
    f (relabel s σ) = relabel (f s) σ := by
  funext i
  exact Equiv.sum_comp σ (fun j => (s (σ i)-s j)⁻¹)

theorem centre_relabel (s : Positions) (σ : Equiv.Perm Label) :
    centre (relabel s σ) = centre s := by
  simp only [centre,relabel,Equiv.sum_comp σ s]

theorem equilibrium_relabel {s : Positions} (h : IsEquilibrium s) (σ : Equiv.Perm Label) :
    IsEquilibrium (relabel s σ) := by
  obtain ⟨inj,r,b⟩ := h
  refine ⟨inj.comp σ.injective,r,fun i => ?_⟩
  rw [← conjugate_force,f_relabel,centre_relabel]
  exact (conjugate_force s (σ i)).trans (b (σ i))

theorem recover_equilibrium {s : Positions} (hs : Function.Injective s)
    (h : IsEquilibrium (anchor s)) : IsEquilibrium s := by
  have rep : s = fun i => gap s * anchor s i + s 0 := by
    funext i; unfold anchor; field_simp [gap_ne hs]; ring
  rw [rep]
  exact affine_equilibrium h (gap_ne hs) _

private theorem affine_double (s : Positions) {a : ℂ} (b : ℂ)
    (h : ∀ i, f (f s) i = s i-centre s) (i : Label) :
    f (f (fun j => a*s j+b)) i = a*s i+b-centre (fun j => a*s j+b) := by
  have rep : f (fun j => a*s j+b) = fun j => a⁻¹*f s j+0 := by
    funext j; rw [f_affine,add_zero]
  rw [rep,f_affine,inv_inv,h,centre_affine]
  ring

def permuteRoot (s : ComplexRoot) (σ : Equiv.Perm Label) : ComplexRoot := by
  let v := relabel s.val σ
  have inj : Function.Injective v := s.property.2.2.1.comp σ.injective
  have winj : Function.Injective (f v) := by
    dsimp only [v]; rw [f_relabel]; exact s.property.2.2.2.1.comp σ.injective
  have double (i : Label) : f (f v) i = v i-centre v := by
    dsimp only [v]; rw [f_relabel,f_relabel,centre_relabel]; exact s.property.2.2.2.2 _
  have gd := gap_ne inj
  have rep : anchor v = fun j => (gap v)⁻¹*v j + (-(gap v)⁻¹*v 0) := by
    funext j; simp only [anchor,div_eq_mul_inv]; ring
  refine ⟨anchor v,by simp [anchor],div_self gd,?_,?_,?_⟩
  · rw [rep]; exact fun i j hh => inj (mul_left_cancel₀ (inv_ne_zero gd) (add_right_cancel hh))
  · rw [rep]
    intro i j hh
    simp only [f_affine,inv_inv] at hh
    exact winj (mul_left_cancel₀ gd hh)
  · rw [rep]; exact affine_double v _ double

def permuteNonphysical (s : NonphysicalRoot) (σ : Equiv.Perm Label) : NonphysicalRoot := by
  refine ⟨permuteRoot s.val σ,fun h => s.property ?_⟩
  have pre := recover_equilibrium (s.val.property.2.2.1.comp σ.injective) h
  have back := equilibrium_relabel pre σ.symm
  change IsEquilibrium (fun i => s.val.val (σ (σ.symm i))) at back
  simpa only [Equiv.apply_symm_apply] using back

@[simp] theorem permuteNonphysical_val (s : NonphysicalRoot) (σ : Equiv.Perm Label) :
    (permuteNonphysical s σ).val.val = anchor (relabel s.val.val σ) := rfl

end EightVortex.Chart
