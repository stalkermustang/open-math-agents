import EightVortex.AxialCertificate

noncomputable section
open scoped BigOperators ComplexConjugate
namespace EightVortex.Axial
open RationalContraction

def liftReal (v : Label → ℝ) : Positions := fun i => (v i:ℂ)
def realForce (v : Label → ℝ) (i : Label) : ℝ := ∑ j, (v i-v j)⁻¹
def mean (v : Label → ℝ) : ℝ := (∑ j, v j)/8

theorem f_real (v : Label → ℝ) : Chart.f (liftReal v) = liftReal (realForce v) := by
  funext i
  simp [Chart.f, liftReal, realForce,Complex.ofReal_sum]

theorem centre_real (v : Label → ℝ) : centre (liftReal v) = (mean v:ℂ) := by
  simp [centre,liftReal,mean,Complex.ofReal_sum]

def move (c : Cert) (u : Row → ℝ) (w : Bool) (i : Label) : ℝ :=
  (pos c w i:ℝ)/(D:ℝ)+dot (fun j => (mat c w i j:ℝ)/(P:ℝ)) u

private theorem denom_move (c : Cert) (u : Row → ℝ) (i : Row) (t : Term) :
    denom (model c) u i t = move c u (tag i) (label c i) -
      move c u (tag i) ((label c i).succAbove t) := by
  simp only [denom,model,diff,slope,Int.cast_sub,move,dot,sub_div,sub_mul,Finset.sum_sub_distrib]
  ring

private theorem centre_linear (c : Cert) (u : Row → ℝ) (i : Row) :
    (model c).b i + dot ((model c).l i) u =
    (if tag i then mean (move c u false) else 0) - move c u (!(tag i)) (label c i) := by
  by_cases ht : tag i = true
  · simp only [model,base8,lin8,ht,if_true,Bool.not_true, Int.cast_sub,Int.cast_mul,Int.cast_ofNat,
      Int.cast_sum,move,dot,mean,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun (k:Label) (j:Row) => (mat c false k j:ℝ)/(P:ℝ)*u j)]
    simp_rw [sub_div,sub_mul,Finset.sum_sub_distrib,Finset.sum_div,Finset.sum_mul]
    simp only [div_mul_eq_mul_div]
    simp_rw [← Finset.sum_div]
    field_simp [D,P]
    ring_nf
    rw [← Finset.sum_mul]
    ring
  · have hf := Bool.eq_false_iff.mpr ht
    simp [model,base8,lin8,hf,move,dot, mul_div_assoc, ← Finset.sum_neg_distrib]
    <;> ring_nf
    <;> simp [← Finset.sum_div,← Finset.sum_mul]

private theorem residual_move (c : Cert) (u : Row → ℝ) (i : Row) :
    field (model c) u i =
    ((if tag i then mean (move c u false) else 0) - move c u (!(tag i)) (label c i)) +
      realForce (move c u (tag i)) (label c i) := by
  rw [field,centre_linear]
  congr 1
  rw [realForce,Fin.sum_univ_succAbove _ (label c i)]
  simp only [sub_self,inv_zero,zero_add,denom_move]

private def first (i : Label) : Row := ⟨i.val,by have := i.isLt; omega⟩
private def last (j : Fin 6) : Row := ⟨8+j.val,by have := j.isLt; omega⟩
private theorem first_props : ∀ i : Label, tag (first i)=false ∧
    (⟨(first i).val%8,Nat.mod_lt _ (by decide)⟩:Label)=i := by decide
private theorem last_props : ∀ j : Fin 6, tag (last j)=true ∧ inner (last j)=j := by decide

theorem move_near {c : Cert} (hl : Layout c) {u : Row → ℝ} (hu : u ∈ parameterBall ℝ)
    (w : Bool) (i : Label) : |move c u w i - (pos c w i:ℝ)/(D:ℝ)| ≤ 1/10^40 := by
  have m (j : Row) : |(mat c w i j:ℝ)/(P:ℝ)| ≤ ceiling := by
    rw [abs_div,abs_of_pos (by norm_num [P] : (0:ℝ)<(P:ℝ)),div_le_iff₀ (by norm_num [P])]
    unfold ceiling
    exact_mod_cast hl.2.2.2.2.1 w i j
  have h (j : Row) : |(mat c w i j:ℝ)/(P:ℝ)*u j| ≤ ceiling*radius := by
    rw [abs_mul]
    exact mul_le_mul (m j) (coord_le hu j) (abs_nonneg _) (by norm_num [ceiling])
  simp only [move,add_sub_cancel_left,dot]
  calc
    _ ≤ ∑ j, |(mat c w i j:ℝ)/(P:ℝ)*u j| := by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun j:Row => (mat c w i j:ℝ)/(P:ℝ)*u j)
    _ ≤ ∑ _j : Row, ceiling*radius := Finset.sum_le_sum fun j _ => h j
    _ ≤ _ := by norm_num [Row,ceiling,radius]

theorem spaced {a b : ℤ} {x y : ℝ} (hc : a+10^108<b)
    (hx : |x-(a:ℝ)/(D:ℝ)| ≤ 1/10^40) (hy : |y-(b:ℝ)/(D:ℝ)| ≤ 1/10^40) : x<y := by
  have h : (a:ℝ) + 10^108 < (b:ℝ) := by exact_mod_cast hc
  norm_num [D] at *
  linarith [(abs_le.mp hx).2,(abs_le.mp hy).1]

/-- An axial chart point includes the real coordinates and their strict order.
The latter makes it possible to count different labelings without identifying
two neighboring certificate boxes. -/
structure Point where
  x : Label → ℝ
  mono : StrictMono x
  root : Chart.IsComplexRoot (liftReal x)
  nonphysical : ¬ IsEquilibrium (liftReal x)

theorem exists_point {c : Cert} (ha : Arithmetic c) (hl : Layout c) :
    ∃ a : Point, |a.x 1 - (pos c false 1:ℝ)/(D:ℝ)| ≤ 1/10^40 := by
  obtain ⟨u,hu,hzero,_⟩ := exists_zero (valid_of_arithmetic ha)
  let s := move c u false
  let w := move c u true
  have hsw (i : Label) : realForce s i = w i := by
    have hh := hzero (first i)
    rw [residual_move] at hh
    simpa [label,(first_props i).1,(first_props i).2,s,w,sub_eq_add_neg] using
      (show realForce (move c u (tag (first i))) (label c (first i)) =
        move c u (!(tag (first i))) (label c (first i)) -
        (if tag (first i) then mean (move c u false) else 0) by linarith)
  have hws (j : Fin 6) : realForce w (c.rows j) = s (c.rows j)-mean s := by
    have hh := hzero (last j)
    rw [residual_move] at hh
    simp only [label,(last_props j).1,(last_props j).2,if_true,Bool.not_true] at hh
    dsimp only [s,w]
    linarith
  have su : StrictMono s := fun i j hij => spaced (hl.2.2.2.2.2.1 i j hij)
    (move_near hl hu false i) (move_near hl hu false j)
  have wu : Function.Injective w := by
    intro i j he
    by_contra hn
    have hh := hl.2.2.2.2.2.2.1 i j hn
    rcases lt_abs.mp hh with h|h
    · exact (spaced (a:=pos c true j) (b:=pos c true i) (by omega) (move_near hl hu true j) (move_near hl hu true i)).ne he.symm
    · exact (spaced (a:=pos c true i) (b:=pos c true j) (by omega) (move_near hl hu true i) (move_near hl hu true j)).ne he
  have hf : Chart.f (liftReal s) = liftReal w := (f_real s).trans (congrArg liftReal (funext hsw))
  have Is : Function.Injective (liftReal s) := Complex.ofReal_injective.comp su.injective
  have Iw : Function.Injective (Chart.f (liftReal s)) := hf ▸ (Complex.ofReal_injective.comp wu)
  have full := (Chart.six_rows_iff (liftReal s) Is Iw hl.2.2.1).2 (by
    intro i hip hiq
    obtain ⟨j,rfl⟩ := hl.2.2.2.1 i hip hiq
    simp only [Chart.residual,hf,f_real,centre_real,liftReal, hws,Complex.ofReal_sub,sub_self])
  have s0 : s 0 = 0 := by simp [s,move,dot,mat,hl.1]
  have s7 : s 7 = 1 := by simp [s,move,dot,mat,hl.2.1,D]
  have root : Chart.IsComplexRoot (liftReal s) := ⟨by simp [liftReal,s0],by simp [liftReal,s7],
    Is,Iw,fun i => sub_eq_zero.mp (full i)⟩
  have np : ¬ IsEquilibrium (liftReal s) := by
    rintro ⟨inj,r,balances⟩
    have positive := rate_pos inj balances
    have ff (i : Label) : w i = r*(s i-mean s) := by
      have hh := (Chart.conjugate_force (liftReal s) i).trans (balances i)
      rw [hf,centre_real] at hh
      simp only [liftReal,Complex.conj_ofReal] at hh
      exact_mod_cast hh
    obtain ⟨i,j,ij,flip⟩ := hl.2.2.2.2.2.2.2
    have dec := spaced flip (move_near hl hu true j) (move_near hl hu true i)
    have inc : w i < w j := by rw [ff,ff]; exact mul_lt_mul_of_pos_left (sub_lt_sub_right (su ij) _) positive
    exact inc.asymm dec
  exact ⟨⟨s,su,root,np⟩,move_near hl hu false 1⟩

end EightVortex.Axial
