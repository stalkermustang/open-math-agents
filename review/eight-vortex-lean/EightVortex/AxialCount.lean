import EightVortex.AxialRoots
import EightVortex.ChartRelabel
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

/-! Count orientations of all strictly ordered real chart roots. -/
noncomputable section
open scoped BigOperators
namespace EightVortex.Axial
open Chart

abbrev Frame := {p : Equiv.Perm Label // p 0 < p 7}

private def flip (p : Equiv.Perm Label) := (Equiv.swap (0:Label) 7).trans p

private theorem flip_flip (p : Equiv.Perm Label) : flip (flip p) = p := by
  ext i; simp [flip]

private def reverseFrames : Frame ≃ {p : Equiv.Perm Label // ¬p 0 < p 7} where
  toFun p := ⟨flip p.val,by simpa [flip] using (not_lt.mpr p.property.le)⟩
  invFun p := ⟨flip p.val,by
    have hn := p.val.injective.ne (by decide : (0:Label)≠7)
    simpa [flip] using (lt_of_le_of_ne (le_of_not_gt p.property) hn.symm)⟩
  left_inv p := Subtype.ext (flip_flip _)
  right_inv p := Subtype.ext (flip_flip _)

theorem card_frame : Fintype.card Frame = 20160 := by
  have half : Fintype.card Frame + Fintype.card Frame = 40320 := calc
    _ = Fintype.card Frame + Fintype.card {p : Equiv.Perm Label // ¬p 0 < p 7} :=
      congrArg (fun n => Fintype.card Frame+n) (Fintype.card_congr reverseFrames)
    _ = Fintype.card (Equiv.Perm Label) := by
      rw [← Fintype.card_sum]
      exact Fintype.card_congr (Equiv.sumCompl (fun p : Equiv.Perm Label => p 0 < p 7))
    _ = 40320 := by rw [Fintype.card_perm,Fintype.card_fin]; decide
  omega

def pointNonphysical (x : Point) : NonphysicalRoot := ⟨⟨liftReal x.x,x.root⟩,x.nonphysical⟩
def placed (x : Point) (p : Frame) := permuteNonphysical (pointNonphysical x) p.val
def coord (x : Point) (p : Frame) (i : Label) :=
  (x.x (p.val i) - x.x (p.val 0)) / (x.x (p.val 7)-x.x (p.val 0))

theorem placed_val (x : Point) (p : Frame) : (placed x p).val.val = liftReal (coord x p) := by
  funext i
  simp [placed,pointNonphysical,anchor,gap,relabel,liftReal,coord]

theorem coord_lt (x : Point) (p : Frame) (i j : Label) :
    coord x p i < coord x p j ↔ p.val i < p.val j := by
  simp only [coord,div_lt_div_iff_of_pos_right (sub_pos.mpr (x.mono p.property)),sub_lt_sub_iff_right,
    x.mono.lt_iff_lt]

private theorem mono_above (f : Label → Label) (hf : StrictMono f) (i : Label) : i ≤ f i := by
  induction i using Fin.induction with
  | zero => exact Fin.zero_le _
  | succ i ih =>
    have step := hf (show i.castSucc < i.succ from Fin.castSucc_lt_succ)
    change i.val ≤ (f i.castSucc).val at ih
    change (f i.castSucc).val < (f i.succ).val at step
    change i.val+1 ≤ (f i.succ).val
    omega

private theorem frame_eq {x y : Point} {p q : Frame} (same : coord x p = coord y q) : p=q := by
  have ord (i j : Label) : p.val i < p.val j ↔ q.val i < q.val j := by
    rw [← coord_lt x p,← coord_lt y q,same]
  have m : StrictMono (fun i => q.val (p.val.symm i)) := by
    intro i j h
    exact (ord _ _).mp (by simpa using h)
  have n : StrictMono (fun i => p.val (q.val.symm i)) := by
    intro i j h
    exact (ord _ _).mpr (by simpa using h)
  apply Subtype.ext
  ext i
  exact le_antisymm (by simpa using mono_above _ m (p.val i))
    (by simpa using mono_above _ n (q.val i))

private theorem unplace (x : Point) (p : Frame) (i : Label) :
    (coord x p (p.val.symm i)-coord x p (p.val.symm 0)) /
      (coord x p (p.val.symm 7)-coord x p (p.val.symm 0)) = x.x i := by
  have zero : x.x 0=0 := by simpa [liftReal] using x.root.1
  have one : x.x 7=1 := by simpa [liftReal] using x.root.2.1
  have nz := (sub_pos.mpr (x.mono p.property)).ne'
  simp only [coord, Equiv.apply_symm_apply,zero,one,← sub_div]
  rw [div_div_div_cancel_right₀ nz]
  ring_nf

/-- Each ordered axial witness consumes exactly one distinct chart point per
orientation-preserving labeling in this collection. -/
def labelled_injection {n : ℕ} (xs : Fin n → Point)
    (separated : Function.Injective (fun k => (xs k).x 1)) :
    (Fin n × Frame) ↪ NonphysicalRoot where
  toFun v := placed (xs v.1) v.2
  inj' := by
    rintro ⟨k,p⟩ ⟨l,q⟩ h
    have same : coord (xs k) p = coord (xs l) q := by
      have hh := congrArg (fun z : NonphysicalRoot => z.val.val) h
      change (placed (xs k) p).val.val = (placed (xs l) q).val.val at hh
      rw [placed_val,placed_val] at hh
      funext i
      exact Complex.ofReal_injective (congrFun hh i)
    obtain rfl := frame_eq same
    have ix : (xs k).x 1 = (xs l).x 1 := by
      rw [← unplace (xs k) p 1, same, unplace]
    exact Prod.ext (separated ix) rfl

end EightVortex.Axial
