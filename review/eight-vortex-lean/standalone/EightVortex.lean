import Mathlib.Data.Complex.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Eight identical planar point vortices

The unconditional lower bound is EightVortex.Newton.at_least_nineteen.
EightVortex.Orbits.occupied_lower gives at least 595440 labeled direct-similarity classes.
EightVortex.exact_if_global_bounds identifies the two outstanding global bounds.
This standalone version needs only the pinned Mathlib imports below.
-/

noncomputable section

section

/-! Physical configurations and their unlabelled similarity classes. -/


open scoped BigOperators ComplexConjugate

namespace EightVortex

abbrev Label := Fin 8
abbrev Positions := Label → ℂ

def centre (z : Positions) : ℂ := (∑ i, z i) / 8

/-- The sum omits the vortex on which the force acts. All circulations are one. -/
def force (z : Positions) (i : Label) : ℂ :=
  ∑ j ∈ Finset.univ.erase i, (z i - z j) / (Complex.normSq (z i - z j) : ℂ)

def Balances (z : Positions) (rate : ℝ) : Prop :=
  ∀ i, force z i = (rate : ℂ) * (z i - centre z)

def IsEquilibrium (z : Positions) : Prop :=
  Function.Injective z ∧ ∃ rate : ℝ, Balances z rate

def orient : Bool → ℂ → ℂ
  | false, z => z
  | true, z => conj z

@[simp] theorem orient_zero (e : Bool) : orient e 0 = 0 := by cases e <;> simp [orient]
@[simp] theorem orient_add (e : Bool) (x y : ℂ) :
    orient e (x + y) = orient e x + orient e y := by cases e <;> simp [orient]
@[simp] theorem orient_mul (e : Bool) (x y : ℂ) :
    orient e (x*y) = orient e x * orient e y := by cases e <;> simp [orient]
@[simp] theorem orient_involutive (e : Bool) (x : ℂ) : orient e (orient e x) = x := by
  cases e <;> simp [orient]
@[simp] theorem orient_comp (e f : Bool) (x : ℂ) :
    orient e (orient f x) = orient (e.xor f) x := by cases e <;> cases f <;> simp [orient]
theorem orient_ne_zero (e : Bool) {a : ℂ} (ha : a ≠ 0) : orient e a ≠ 0 := by
  intro h
  have h' := congrArg (orient e) h
  exact ha (by simpa using h')

/-- A nonzero complex multiplier rotates and rescales, the offset translates,
the Boolean optionally reflects, and the permutation relabels all eight vortices. -/
def Similar (z w : Positions) : Prop :=
  ∃ (σ : Equiv.Perm Label) (a b : ℂ) (e : Bool),
    a ≠ 0 ∧ ∀ i, w i = a * orient e (z (σ i)) + b

@[refl] theorem similar_refl (z : Positions) : Similar z z := by
  exact ⟨Equiv.refl _, 1, 0, false, one_ne_zero, fun i => by simp [orient]⟩

@[symm] theorem similar_symm {z w : Positions} (h : Similar z w) : Similar w z := by
  obtain ⟨σ, a, b, e, ha, h⟩ := h
  have hn := orient_ne_zero e ha
  refine ⟨σ.symm, (orient e a)⁻¹, -(orient e a)⁻¹ * orient e b, e, inv_ne_zero hn, ?_⟩
  intro i
  rw [h (σ.symm i), σ.apply_symm_apply, orient_add, orient_mul, orient_involutive]
  field_simp
  ring

@[trans] theorem similar_trans {z w v : Positions} (h : Similar z w)
    (h' : Similar w v) : Similar z v := by
  obtain ⟨σ, a, b, e, ha, h⟩ := h
  obtain ⟨τ, c, d, f, hc, h'⟩ := h'
  refine ⟨τ.trans σ, c * orient f a, c * orient f b + d, f.xor e,
    mul_ne_zero hc (orient_ne_zero f ha), ?_⟩
  intro i
  rw [h' i, h (τ i), orient_add, orient_mul, orient_comp]
  simp only [Equiv.trans_apply]
  ring

abbrev Equilibrium := {z : Positions // IsEquilibrium z}

def shapeSetoid : Setoid Equilibrium where
  r z w := Similar z.val w.val
  iseqv := ⟨fun z => similar_refl z.val, similar_symm, similar_trans⟩

abbrev Shape := Quotient shapeSetoid

/-- A bijection expresses both finiteness and the exact count without assuming finiteness. -/
def ExactlyNineteen : Prop := Nonempty (Shape ≃ Fin 19)

/-- The ordinary list formulation of the same target, with existence and uniqueness
of the representative for every equilibrium. -/
theorem exactlyNineteen_iff_list : ExactlyNineteen ↔
    ∃ rep : Fin 19 → Equilibrium, ∀ z : Equilibrium, ∃! i, Similar (rep i).val z.val := by
  classical
  constructor
  · rintro ⟨e⟩
    let rep : Fin 19 → Equilibrium := fun i => (e.symm i).out
    have hrep (i : Fin 19) : Quotient.mk shapeSetoid (rep i) = e.symm i :=
      Quotient.out_eq _
    refine ⟨rep, fun z => ⟨e (Quotient.mk shapeSetoid z), ?_, ?_⟩⟩
    · apply Quotient.exact (s := shapeSetoid)
      rw [hrep, e.symm_apply_apply]
    · intro i hi
      have hq := Quotient.sound (s := shapeSetoid) hi
      change Quotient.mk shapeSetoid (rep i) = Quotient.mk shapeSetoid z at hq
      rw [hrep] at hq
      simpa using congrArg e hq
  · rintro ⟨rep, hrep⟩
    let f : Fin 19 → Shape := fun i => Quotient.mk shapeSetoid (rep i)
    have hinj : Function.Injective f := by
      intro i j h
      have hij : Similar (rep i).val (rep j).val := Quotient.exact h
      exact (hrep (rep j)).unique hij (similar_refl _)
    have hsurj : Function.Surjective f := by
      intro z
      induction z using Quotient.inductionOn with
      | _ w =>
        obtain ⟨i, hi, _⟩ := hrep w
        exact ⟨i, Quotient.sound (s := shapeSetoid) hi⟩
    exact ⟨(Equiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

end EightVortex

end

section

/-! Pair cancellation and removal of translation and scale in the physical equations. -/


open scoped BigOperators ComplexConjugate

namespace EightVortex

theorem force_reciprocal (z : Positions) (i : Label) :
    force z i = ∑ j, (conj (z i - z j))⁻¹ := by
  unfold force
  have reciprocal (x : ℂ) : x / (Complex.normSq x : ℂ) = (conj x)⁻¹ := by
    rw [Complex.inv_def]
    simp [div_eq_mul_inv]
  simp_rw [reciprocal]
  simp

/-- Every unordered pair contributes precisely one to the complex moment of the force. -/
theorem virial (z : Positions) (hz : Function.Injective z) (c : ℂ) :
    ∑ i, conj (z i - c) * force z i = 28 := by
  classical
  let p (i j : Label) := conj (z i-c) * (conj (z i-z j))⁻¹
  have pair (i j : Label) : p i j + p j i = 1 - (if j = i then 1 else 0) := by
    by_cases h : j = i
    · subst j
      simp [p]
    · have hn : conj (z i) - conj (z j) ≠ 0 := sub_ne_zero.mpr <| by
        intro eq
        exact h (hz (by simpa using congrArg (starRingEnd ℂ) eq)).symm
      simp only [p, map_sub, if_neg h, sub_zero]
      rw [show conj (z j) - conj (z i) = -(conj (z i) - conj (z j)) by ring, inv_neg]
      field_simp
      ring
  have swap : (∑ i, ∑ j, p j i) = ∑ i, ∑ j, p i j := Finset.sum_comm
  have total : (∑ i, ∑ j, p i j) + (∑ i, ∑ j, p j i) = 56 := by
    simp_rw [← Finset.sum_add_distrib, pair, Finset.sum_sub_distrib]
    norm_num
  rw [swap] at total
  simp_rw [force_reciprocal, Finset.mul_sum]
  change (∑ i, ∑ j, p i j) = 28
  linear_combination (1 / 2 : ℂ) * total

def inertia (z : Positions) : ℝ := ∑ i, Complex.normSq (z i - centre z)

theorem rate_mul_inertia {z : Positions} (hz : Function.Injective z) {rate : ℝ}
    (h : Balances z rate) : rate * inertia z = 28 := by
  have hv := virial z hz (centre z)
  unfold Balances at h
  simp_rw [h] at hv
  apply Complex.ofReal_injective
  push_cast
  simp only [inertia, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self, Finset.mul_sum]
  convert hv using 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem rate_pos {z : Positions} (hz : Function.Injective z) {rate : ℝ}
    (h : Balances z rate) : 0 < rate := by
  have nonneg : 0 ≤ inertia z := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg _
  have hp : 0 < rate * inertia z := by rw [rate_mul_inertia hz h]; norm_num
  exact pos_of_mul_pos_left hp nonneg

theorem centre_affine (z : Positions) (a b : ℂ) :
    centre (fun i => a * z i + b) = a * centre z + b := by
  simp [centre, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem centre_orient (e : Bool) (σ : Equiv.Perm Label) (z : Positions) :
    centre (fun i => orient e (z (σ i))) = orient e (centre z) := by
  unfold centre
  rw [Equiv.sum_comp σ (fun i => orient e (z i))]
  cases e
  · rfl
  · simp [orient, map_sum, map_ofNat]

@[simp] theorem orient_sub (e : Bool) (x y : ℂ) :
    orient e (x-y) = orient e x - orient e y := by cases e <;> simp [orient]

@[simp] theorem normSq_orient (e : Bool) (x : ℂ) :
    Complex.normSq (orient e x) = Complex.normSq x := by cases e <;> simp [orient]

theorem force_affine (z : Positions) (a b : ℂ) (i : Label) :
    force (fun j => a*z j+b) i = (conj a)⁻¹ * force z i := by
  simp_rw [force_reciprocal, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show a*z i+b-(a*z j+b) = a*(z i-z j) by ring, map_mul, mul_inv]

def UnitEquilibrium (w : Positions) : Prop :=
  Function.Injective w ∧ centre w = 0 ∧ ∀ i, force w i = w i

theorem UnitEquilibrium.isEquilibrium {w : Positions} (h : UnitEquilibrium w) :
    IsEquilibrium w := by
  exact ⟨h.1, 1, fun i => by simp [h.2.1, h.2.2 i]⟩

/-- Every physical equilibrium is similar to a centered solution with multiplier one. -/
theorem normalize {z : Positions} (hz : IsEquilibrium z) :
    ∃ w : Positions, Similar z w ∧ UnitEquilibrium w := by
  obtain ⟨inj, rate, h⟩ := hz
  have pos := rate_pos inj h
  let a : ℂ := (Real.sqrt rate : ℂ)
  have ha : a ≠ 0 := by
    dsimp [a]
    exact_mod_cast (Real.sqrt_pos.mpr pos).ne'
  have ha2 : a*a = (rate : ℂ) := by
    dsimp [a]
    exact_mod_cast Real.mul_self_sqrt pos.le
  have hconj : conj a = a := Complex.conj_ofReal _
  let w : Positions := fun i => a*z i + -(a*centre z)
  refine ⟨w, ⟨Equiv.refl _, a, -(a*centre z), false, ha, fun _ => rfl⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact inj (mul_left_cancel₀ ha (add_right_cancel hij))
  · exact (centre_affine z a _).trans (add_neg_cancel _)
  · intro i
    change force (fun j => a*z j + -(a*centre z)) i = a*z i + -(a*centre z)
    rw [force_affine, hconj, h i, ← ha2]
    field_simp
    ring

end EightVortex

end

section

/-! Labeled physical configurations modulo direct similarities of the plane. -/


open scoped BigOperators

namespace EightVortex

/-- Translations, rotations and positive scalings preserve every label. Reflection
and relabeling are deliberately absent at this intermediate stage of the count. -/
def LabelEquivalent (z w : Equilibrium) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ∀ i, w.val i = a * z.val i + b

def labelledSetoid : Setoid Equilibrium where
  r := LabelEquivalent
  iseqv := by
    constructor
    · exact fun z => ⟨1, 0, one_ne_zero, fun i => by simp⟩
    · rintro z w ⟨a, b, ha, hw⟩
      exact ⟨a⁻¹, -a⁻¹*b, inv_ne_zero ha, fun i => by rw [hw]; field_simp; ring⟩
    · rintro z w v ⟨a, b, ha, hw⟩ ⟨c, d, hc, hv⟩
      exact ⟨c*a, c*b+d, mul_ne_zero hc ha, fun i => by rw [hv, hw]; ring⟩

abbrev Labelled := Quotient labelledSetoid

def shapeOf : Labelled → Shape :=
  Quotient.map id (by
    rintro z w ⟨a, b, ha, hw⟩
    exact ⟨Equiv.refl _, a, b, false, ha, hw⟩)

theorem shapeOf_surjective : Function.Surjective shapeOf := by
  intro q
  induction q using Quotient.inductionOn with
  | _ z => exact ⟨Quotient.mk labelledSetoid z, rfl⟩

end EightVortex

end

section

/-! Integer centers from PR 222750, originally certified in PR 218342 (Apache-2.0).
Coordinates are measured in units of 10⁻¹⁴. Each row includes the fixed final zero.
The auxiliary integer bounds and pair indices are checked by the Lean kernel. -/

namespace EightVortex.Seeds

def scale : ℤ := 100000000000000
def radius : ℤ := 100000

private def table : Array (Array (ℤ × ℤ)) := #[
  #[(-196536970930166, -180032255137862), (161867404281303, -2316975711034), (-117794489073452, -111044510396222), (62173433116178, -8925660456268), (-47160078072909, 121302085647531), (-39817131328942, -48577765003818), (-89262454887197, 229595081057673), (266530286895184, 0)],
  #[(132693508676704, 16060475551410), (29138102670548, 56367070441157), (-88774926496450, -171733300270505), (-143832320878428, 202931585538066), (-63627775961896, 117545787870152), (80650179682921, -181827617902695), (-194981495743723, -39344001227587), (248734728050324, 0)],
  #[(75146365673918, -1), (94975851775676, -182717039618863), (94975851775677, 182717039618863), (-94975851775677, -182717039618863), (-75146365673918, 0), (-222578448531768, 1), (-94975851775676, 182717039618863), (222578448531768, 0)],
  #[(113693760966163, -152425980642814), (107771851700920, 48788612066388), (-37479253032182, -187020502883554), (-79134608764455, 217258599933500), (8957896598551, 117961251158757), (-182132225152325, 54660803311122), (-162899362342630, -99222782943398), (231221940025959, 0)],
  #[(157795511756412, -6276041563152), (-34459267096425, -52965252019778), (-148158327494680, 139064007380048), (-211272248214658, -158564743058453), (35021242205934, 200157939510208), (59353826079993, -21676769593448), (-122437396450136, -99739140655425), (264156659213561, 0)],
  #[(112212837586158, -165308375121796), (-216459958629579, 0), (-66043688914906, -44831060327941), (-112212837586158, 165308375121796), (-79901824418535, -201173090010837), (79901824418535, 201173090010837), (66043688914906, 44831060327941), (216459958629579, 0)],
  #[(-117271743626567, 41933438844037), (-119619118710522, -164601308192049), (67263758188271, -192036223286144), (31200931307745, 212536462559273), (124375872321030, 6458910967398), (-233991326940685, 70214319165806), (3742647316766, 25494399941678), (244298980143963, 0)],
  #[(-57513932463586, -125328261705678), (138554391884786, -7664453725113), (-198951032057882, 132816905327225), (52417622330968, 199441225639275), (-112100977626139, -225367844024764), (25994590959262, -32102561951897), (-100325386475226, 58204990440953), (251924723447816, 0)],
  #[(-23062098394954, -230541921425888), (-23062098394954, 230541921425888), (-177167704594152, 85536181690032), (115709984451206, 0), (-177167704594152, -85536181690032), (21468246688106, 105932279376323), (21468246688106, -105932279376323), (241813128150794, 0)],
  #[(-138742988208103, 0), (-150844893539804, 145499465328296), (-150844893539804, -145499465328296), (85449666006742, 85693635985101), (22486293511425, 214677544584009), (22486293511425, -214677544584009), (85449666006742, -85693635985101), (224560856251379, 0)],
  #[(-148179296416003, -169404033826499), (-54306432445879, -62085115407961), (2826522646499, 110700798918064), (84697563307628, -189682208026292), (-199265982786079, 58703367674072), (109340177091140, 17532306894615), (-31449252430022, 234234883774001), (236336701032716, 0)],
  #[(-33709216827450, 207371604188961), (178979229057309, -2268525127032), (-264341447173478, -88272368575463), (-169045500990966, -58841560439147), (2694748994057, -16577496435015), (89652536541394, -6679521853701), (-82920880024293, -34732131758603), (278690530423427, 0)],
  #[(97234874558270, -92372458454874), (-215382542387451, -14694302453495), (11408255392971, -222283149033580), (100285811653063, 101973380079966), (-96699131725865, -105380701209047), (-123058400011027, 116904629066291), (3635422624742, 215852602004740), (222575709895298, 0)],
  #[(0, -113419823570756), (0, -239031260761388), (-239031260761388, 0), (0, 113419823570756), (0, 239031260761388), (113419823570756, 0), (-113419823570756, 0), (239031260761388, 0)],
  #[(0, -187082869338697), (-132287565553229, -132287565553229), (132287565553230, 132287565553230), (0, 187082869338697), (-132287565553230, 132287565553230), (-187082869338697, 0), (132287565553230, -132287565553230), (187082869338697, 0)],
  #[(52281834210180, 0), (-261915792633617, 0), (-52281834210180, 0), (-154490379255356, 0), (0, 211658805860421), (0, -211658805860421), (154490379255356, 0), (261915792633617, 0)],
  #[(124697960371747, 156366296493606), (124697960371747, -156366296493606), (-44504186791263, -194985582436365), (-180193773580484, -86776747823512), (-44504186791263, 194985582436365), (0, 0), (-180193773580484, 86776747823512), (200000000000000, 0)],
  #[(115719371244678, 0), (-38118699020732, 0), (-198165675669584, 0), (-115719371244678, 0), (198165675669584, 0), (-293063742025724, 0), (38118699020732, 0), (293063742025724, 0)],
  #[(-104334182904447, 104334182904447), (104334182904447, -104334182904447), (-104334182904447, -104334182904447), (-219610465495893, 0), (0, 219610465495893), (104334182904447, 104334182904447), (0, -219610465495893), (219610465495893, 0)]]

def point (k : Fin 19) (i : Label) : ℤ × ℤ := ((table.getD k.val #[]).getD i.val (0, 0))

private def bounds : Array (ℤ × ℤ) := #[
  (9982562544557078863610439316, 9982562643255725973645580381),
  (12348343643128308529940523161, 12348343762250789572156820345),
  (21736218996831114720166622500, 21736219114776781046447022501),
  (14549051654781494923488244322, 14549051789170770279278644322),
  (9779865533829416595649379624, 9779865633910677077847779624),
  (24634878086905807406251196410, 24634878233084542690397116457),
  (14423269262795368726878607285, 14423269371348395867232012893),
  (12911575881201840749772443669, 12911575978029668980286843669),
  (15902002800477683259756169744, 15902002901360198259426569744),
  (20601234876656582049115722953, 20601235030214406924495722953),
  (16435498815166157516466411410, 16435498936101783246253762001),
  (7659626674432098093330716244, 7659626754682440811074158165),
  (22309774801305875330617030117, 22309774969265572595322060100),
  (15778233102851513116455759424, 15778233203340662908961359424),
  (20502525242108435975921505465, 20502525391774731446879105465),
  (10446586639368353481810470976, 10446586721135189557951270976),
  (30120815753741943109444986450, 30120815920722976855209656576),
  (5812140829637659766477663296, 5812140890627578239648863296),
  (24174242962597330631727546725, 24174243138285703028441946725)]

def lower (k : Fin 19) : ℤ := (bounds.getD k.val (0, 0)).1
def upper (k : Fin 19) : ℤ := (bounds.getD k.val (0, 0)).2

private def indices : Array (Label × Label) :=
  #[(1, 3), (0, 1), (0, 7), (1, 4), (1, 5), (2, 4), (4, 7), (1, 7), (3, 7), (3, 4), (5, 7), (4, 5), (1, 4), (0, 1), (0, 1), (0, 6), (3, 6), (1, 6), (0, 3)]

def nearestPair (k : Fin 19) : Label × Label := indices.getD k.val (0, 1)

def componentLow (d : ℤ) := (max 0 (|d| - 2*radius))^2
def componentHigh (d : ℤ) := (|d| + 2*radius)^2

def pairLow (k : Fin 19) (i j : Label) : ℤ :=
  componentLow ((point k i).1 - (point k j).1) +
  componentLow ((point k i).2 - (point k j).2)

def pairHigh (k : Fin 19) (i j : Label) : ℤ :=
  componentHigh ((point k i).1 - (point k j).1) +
  componentHigh ((point k i).2 - (point k j).2)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem checked_lowers : ∀ (k : Fin 19) (i j : Label), i ≠ j → lower k ≤ pairLow k i j := by
  decide

set_option maxRecDepth 16000 in
theorem checked_uppers : ∀ k : Fin 19, (nearestPair k).1 ≠ (nearestPair k).2 ∧
    pairHigh k (nearestPair k).1 (nearestPair k).2 ≤ upper k := by decide

set_option maxRecDepth 16000 in
theorem checked_separation : ∀ k l : Fin 19, k ≠ l → upper k < lower l ∨ upper l < lower k := by
  decide

end EightVortex.Seeds

end

section

/-! Geometric meaning of the nineteen physical seed boxes.
These inequalities hold for every point in each box, including its boundary. -/

open scoped BigOperators ComplexConjugate
namespace EightVortex

theorem UnitEquilibrium.inertia_eq {z : Positions} (h : UnitEquilibrium z) :
    inertia z = 28 := by
  have h1 : Balances z 1 := fun i => by simp [h.2.1, h.2.2 i]
  simpa using rate_mul_inertia h.1 h1

theorem inertia_transform (z : Positions) (σ : Equiv.Perm Label) (a b : ℂ) (e : Bool) :
    inertia (fun i => a * orient e (z (σ i)) + b) = Complex.normSq a * inertia z := by
  unfold inertia
  rw [centre_affine, centre_orient]
  have eqn (i : Label) : a * orient e (z (σ i)) + b - (a * orient e (centre z) + b) =
      a * orient e (z (σ i) - centre z) := by rw [orient_sub]; ring
  simp_rw [eqn, Complex.normSq_mul, normSq_orient, ← Finset.mul_sum]
  rw [Equiv.sum_comp σ (fun i => Complex.normSq (z i - centre z))]

theorem unit_distance_perm {z w : Positions} (hz : UnitEquilibrium z)
    (hw : UnitEquilibrium w) (h : Similar z w) :
    ∃ σ : Equiv.Perm Label, ∀ i j,
      Complex.normSq (w i-w j) = Complex.normSq (z (σ i)-z (σ j)) := by
  obtain ⟨σ, a, b, e, _, transform⟩ := h
  have it := inertia_transform z σ a b e
  rw [← funext transform, hz.inertia_eq, hw.inertia_eq] at it
  have ha : Complex.normSq a = 1 := by linarith
  refine ⟨σ, fun i j => ?_⟩
  rw [transform i, transform j, show a * orient e (z (σ i)) + b - (a * orient e (z (σ j)) + b) =
    a * orient e (z (σ i)-z (σ j)) by rw [orient_sub]; ring]
  rw [Complex.normSq_mul, normSq_orient, ha, one_mul]

namespace Seeds

/-- The radius is 10⁻⁹ in ordinary coordinates. The source integers use a 10¹⁴ scale. -/
def InBox (k : Fin 19) (z : Positions) : Prop := ∀ i,
  |(scale : ℝ) * (z i).re - ((point k i).1 : ℝ)| ≤ (radius : ℝ) ∧
  |(scale : ℝ) * (z i).im - ((point k i).2 : ℝ)| ≤ (radius : ℝ)

private theorem component_bounds {x y : ℝ} {a b : ℤ}
    (hx : |x-(a:ℝ)| ≤ (radius:ℝ)) (hy : |y-(b:ℝ)| ≤ (radius:ℝ)) :
    (componentLow (a-b) : ℝ) ≤ (x-y)^2 ∧ (x-y)^2 ≤ (componentHigh (a-b) : ℝ) := by
  have err : |(x-y)-((a:ℝ)-(b:ℝ))| ≤ 2*(radius:ℝ) := calc
    _ = |(x-(a:ℝ))-(y-(b:ℝ))| := by congr 1; ring
    _ ≤ |x-(a:ℝ)| + |y-(b:ℝ)| := abs_sub _ _
    _ ≤ _ := by linarith
  have upperAbs : |x-y| ≤ |(a:ℝ)-(b:ℝ)| + 2*(radius:ℝ) := calc
    _ = |(a:ℝ)-(b:ℝ) + ((x-y)-((a:ℝ)-(b:ℝ)))| := by congr 1; ring
    _ ≤ _ := (abs_add_le ..).trans (add_le_add le_rfl err)
  have lowerAbs : |(a:ℝ)-(b:ℝ)| ≤ |x-y| + 2*(radius:ℝ) := calc
    _ = |(x-y)-((x-y)-((a:ℝ)-(b:ℝ)))| := by congr 1; ring
    _ ≤ _ := (abs_sub ..).trans (add_le_add le_rfl err)
  have hlo : max 0 (|(a:ℝ)-(b:ℝ)|-2*(radius:ℝ)) ≤ |x-y| :=
    max_le (abs_nonneg _) (by linarith)
  unfold componentLow componentHigh
  push_cast
  rw [← sq_abs (x-y)]
  exact ⟨pow_le_pow_left₀ (le_max_left _ _) hlo _, pow_le_pow_left₀ (abs_nonneg _) upperAbs _⟩

def scaledDistance (z : Positions) (i j : Label) : ℝ :=
  (scale:ℝ)^2 * Complex.normSq (z i-z j)

theorem pair_bounds {k : Fin 19} {z : Positions} (h : InBox k z) (i j : Label) :
    (pairLow k i j : ℝ) ≤ scaledDistance z i j ∧ scaledDistance z i j ≤ (pairHigh k i j : ℝ) := by
  obtain ⟨xlo, xhi⟩ := component_bounds (h i).1 (h j).1
  obtain ⟨ylo, yhi⟩ := component_bounds (h i).2 (h j).2
  have expr : scaledDistance z i j =
       ((scale:ℝ)*(z i).re-(scale:ℝ)*(z j).re)^2 +
       ((scale:ℝ)*(z i).im-(scale:ℝ)*(z j).im)^2 := by
    simp [scaledDistance, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    ring
  rw [expr]
  unfold pairLow pairHigh
  push_cast
  exact ⟨add_le_add xlo ylo, add_le_add xhi yhi⟩

private theorem smaller_not_similar {k l : Fin 19} {z w : Positions}
    (hz : UnitEquilibrium z) (hw : UnitEquilibrium w)
    (bz : InBox k z) (bw : InBox l w) (lt : upper l < lower k) :
    ¬ Similar z w := by
  intro h
  obtain ⟨σ, hs⟩ := unit_distance_perm hz hw h
  let i := (nearestPair l).1
  let j := (nearestPair l).2
  obtain ⟨hne, hpair⟩ := checked_uppers l
  have hne' : σ i ≠ σ j := fun e => hne (σ.injective e)
  have low : (lower k : ℝ) ≤ scaledDistance z (σ i) (σ j) :=
    le_trans (by exact_mod_cast checked_lowers k (σ i) (σ j) hne') (pair_bounds bz _ _).1
  have high : scaledDistance w i j ≤ (upper l : ℝ) :=
    le_trans (pair_bounds bw _ _).2 (by exact_mod_cast hpair)
  have eqdist : scaledDistance w i j = scaledDistance z (σ i) (σ j) :=
    congrArg (fun t => (scale : ℝ)^2*t) (hs _ _)
  have impossible : (upper l : ℝ) < (lower k : ℝ) := by exact_mod_cast lt
  linarith

/-- Any normalized equilibria in distinct submitted boxes represent distinct shapes. -/
theorem boxes_distinguish {k l : Fin 19} {z w : Positions} (ne : k ≠ l)
    (hz : UnitEquilibrium z) (hw : UnitEquilibrium w) (bz : InBox k z) (bw : InBox l w) :
    ¬ Similar z w := by
  rcases checked_separation k l ne with lt | lt
  · exact fun h => smaller_not_similar hw hz bw bz lt (similar_symm h)
  · exact smaller_not_similar hz hw bz bw lt

theorem nineteen_of_box_roots (roots : ∀ k : Fin 19, ∃ z : Positions, UnitEquilibrium z ∧ InBox k z) :
    Nonempty (Fin 19 ↪ Shape) := by
  choose z hz hb using roots
  let f (k : Fin 19) := Quotient.mk shapeSetoid ⟨z k, (hz k).isEquilibrium⟩
  refine ⟨⟨f, fun {k l} e => ?_⟩⟩
  by_contra ne
  exact boxes_distinguish ne (hz k) (hz l) (hb k) (hb l) (Quotient.exact e)

end Seeds
end EightVortex

end

section

/-! Restoring the equation removed to fix the orientation of a configuration. -/

open scoped BigOperators ComplexConjugate
namespace EightVortex

theorem sum_force (z : Positions) : ∑ i, force z i = 0 := by
  let p (i j : Label) := (conj (z i - z j))⁻¹
  have skew (i j : Label) : p j i = -p i j := by
    simp [p, ← inv_neg, neg_sub]
  have h : (∑ i, ∑ j, p i j) = ∑ i, ∑ j, p j i := Finset.sum_comm
  have negated : (∑ i, ∑ j, p j i) = -(∑ i, ∑ j, p i j) := calc
    _ = ∑ i, ∑ j, -p i j := Finset.sum_congr rfl fun i _ =>
      Finset.sum_congr rfl fun j _ => skew i j
    _ = _ := by simp
  have h' := h.trans negated
  simp_rw [force_reciprocal]
  change (∑ i, ∑ j, p i j) = 0
  linear_combination (1/2 : ℂ) * h'

def component (b : Bool) (z : ℂ) : ℝ := if b then z.im else z.re

@[simp] theorem component_add (b : Bool) (z w : ℂ) :
    component b (z+w) = component b z + component b w := by cases b <;> rfl
@[simp] theorem component_sub (b : Bool) (z w : ℂ) :
    component b (z-w) = component b z - component b w := by cases b <;> rfl
@[simp] theorem component_zero (b : Bool) : component b 0 = 0 := by cases b <;> rfl
@[simp] theorem component_mul_real (b : Bool) (z : ℂ) (t : ℝ) :
    component b (z*(t:ℂ)) = component b z * t := by cases b <;> simp [component]
theorem abs_component_le (b : Bool) (z : ℂ) : |component b z| ≤ ‖z‖ := by
  cases b
  · exact Complex.abs_re_le_norm _
  · exact Complex.abs_im_le_norm _

theorem component_sum {ι} [Fintype ι] (b : Bool) (f : ι → ℂ) :
    component b (∑ i, f i) = ∑ i, component b (f i) := by
  cases b <;> simp [component]

def gaugedField (z : Positions) (v : Label × Bool) : ℝ :=
  if v = (7,true) then (z 7).im else component v.2 (force z v.1 - z v.1)

theorem unit_of_gauged {z : Positions} (hi : Function.Injective z) (ha : 0 < (z 7).re)
    (hf : ∀ v, gaugedField z v = 0) : UnitEquilibrium z := by
  let residual (i : Label) := force z i-z i
  have hre (i : Label) : (residual i).re = 0 := by
    simpa [residual, gaugedField, component] using hf (i, false)
  have him (i : Label) (h : i ≠ 7) : (residual i).im = 0 := by
    simpa [residual, gaugedField, component, h] using hf (i, true)
  have hex (i : Label) (h : i ≠ 7) : residual i = 0 :=
    Complex.ext (hre _) (him _ h)
  have torque : (∑ i, conj (z i)*residual i).im = 0 := by
    simp_rw [residual, mul_sub, Finset.sum_sub_distrib]
    have hv := virial z hi 0
    simp only [sub_zero] at hv
    simp_rw [hv, ← Complex.normSq_eq_conj_mul_self, ← Complex.ofReal_sum]
    norm_num
  have hsum : (∑ i, conj (z i)*residual i) = conj (z 7)*residual 7 :=
    Finset.sum_eq_single 7 (fun j _ hj => by simp [hex j hj]) (by simp)
  rw [hsum, Complex.mul_im, Complex.conj_re, Complex.conj_im, hre, mul_zero, add_zero] at torque
  have h7 := (mul_eq_zero.mp torque).resolve_left ha.ne'
  have zeros (i : Label) : force z i = z i := by
    apply sub_eq_zero.mp
    by_cases he : i = 7
    · subst i; exact Complex.ext (hre _) h7
    · exact hex i he
  have summation := sum_force z
  simp_rw [zeros] at summation
  exact ⟨hi, by simp [centre, summation], zeros⟩

end EightVortex

end

section

/-! Integer certificates for nineteen local roots. The approximate inverses below
are proposals. All bounds on them are separate kernel-checked integer theorems. -/

open scoped BigOperators
namespace EightVortex.Newton

set_option maxRecDepth 16000

abbrev Coord := Label × Bool
abbrev GaussianPair := ℤ × ℤ
def pos (v : Coord) := 2*v.1.val + (if v.2 then 1 else 0)
def gDen : ℤ := 100000000000000000000
def aDen : ℤ := 10000000000
def gauge : Coord := (7, true)
def gmul (u v : GaussianPair) := (u.1*v.1-u.2*v.2, u.1*v.2+u.2*v.1)
def gconj (u : GaussianPair) := (u.1, -u.2)
def gscale (d : ℤ) (u : GaussianPair) := (d*u.1, d*u.2)
def part {T : Type} (b : Bool) (x : T × T) := if b then x.2 else x.1

private def aBlock0 : Array (Array ℤ) :=
  #[#[4380335901, -9933715411, -1036281901, 5686272773, -205313742, -1079414610, -1844768168, 7658049280, -2640068891, 780160791, -3395429682, 4086977062, -4560842221, -443665819, -697631297, 6754664066], #[-9933715411, 5230586684, 88595632, -6113805363, -1632579202, -1205560891, 446278850, -8261643163, 3566900723, -1213377836, 1990531754, -5978053682, 5508729458, 167946645, -34741804, -7373907604], #[-1036281901, 88595632, -4446913773, -189879357, -971933095, -358811469, -2341479208, -227783964, 778792596, 830027288, -1199905904, -934843502, 1234073540, 879626418, -2016352256, 86931048], #[5686272773, -6113805363, -189879357, 7563862619, 3476540093, -3579946408, 54241154, 2713026613, -3559931930, -1036948951, 1397193203, -1017233217, -6934072133, -2455821684, 69636197, 6073133608], #[-205313742, -1632579202, -971933095, 3476540093, -826807931, -3656113511, -1712492979, 4564165968, -938331613, 319172650, -2613857590, 1375963738, -2069044585, -280849849, -662218464, 4166299886], #[-1079414610, -1205560891, -358811469, -3579946408, -3656113511, -747011878, -357593952, -4752681568, 2132125042, -657938702, 227658338, -3671918970, 3417645649, 195504810, -325495488, -4419553607], #[-1844768168, 446278850, -2341479208, 54241154, -1712492979, -357593952, -5300239424, -1066562813, 1701699584, 1123338227, -2126625730, -1414446433, 3185491137, 1549628502, -1561585213, 334883535], #[7658049280, -8261643163, -227783964, 2713026613, 4564165968, -4752681568, -1066562813, 6679751115, -4137613473, -526641419, 1425618254, -1036357831, -8084202581, -2482757008, -131670671, 2332696739], #[-2640068891, 3566900723, 778792596, -3559931930, -938331613, 2132125042, 1701699584, -4137613473, -941957838, 795279708, 1313605435, 266888108, -9652604442, -3614803961, 378865169, -4551155783], #[780160791, -1213377836, 830027288, -1036948951, 319172650, -657938702, 1123338227, -526641419, 795279708, -4792376622, 11226755, 120988355, -4430648752, -3663112671, 571443333, -1769407846], #[-3395429682, 1990531754, -1199905904, 1397193203, -2613857590, 227658338, -2126625730, 1425618254, 1313605435, 11226755, -2757436279, -3603936504, 1596739308, 374306508, -817089557, 1822598308], #[4086977062, -5978053682, -934843502, -1017233217, 1375963738, -3671918970, -1414446433, -1036357831, 266888108, 120988355, -3603936504, -194523927, 921103622, 283192828, -697706092, -1493906445], #[-4560842221, 5508729458, 1234073540, -6934072133, -2069044585, 3417645649, 3185491137, -8084202581, -9652604442, -4430648752, 1596739308, 921103622, -237180728, 987223677, 503367991, -8614221060], #[-443665819, 167946645, 879626418, -2455821684, -280849849, 195504810, 1549628502, -2482757008, -3614803961, -3663112671, 374306508, 283192828, 987223677, -5394007766, 548534524, -3349054846], #[-697631297, -34741804, -2016352256, 69636197, -662218464, -325495488, -1561585213, -131670671, 378865169, 571443333, -817089557, -697706092, 503367991, 548534524, -5127356373, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock1 : Array (Array ℤ) :=
  #[#[-6110246810, 2167406812, -3489385075, 909789827, 2957788872, -1853931382, -2274428936, -69353842, -2559707101, 774576435, 3798057246, 751966338, 411854149, -3326141088, -2733932344, -645686900], #[2167406812, 10887275684, -1012675816, 2581938703, 6796459892, -3387457196, -10291033438, -7732285249, -5066829934, -3344023233, 5641261487, 4538516465, 1959334177, -8209225239, -193923180, 5334739934], #[-3489385075, -1012675816, -4721179694, 3877814302, 3413900261, -1645679728, -4114711154, -1193435125, -3442763655, 736572600, 3222184461, 1096742890, 876918413, -4125491135, -1744963557, -2266152012], #[909789827, 2581938703, 3877814302, 4844273891, 3545642947, -1271828243, -9525703926, -8272385107, -2945881840, -3666670114, 2148512749, 1815766083, 1601921891, -4859642279, 387904050, 1171452933], #[2957788872, 6796459892, 3413900261, 3545642947, -10400091733, -1680572218, -4623189035, -4474657591, -111634320, -1921893225, -3821172086, 2624191648, 1995181977, 2015103701, 589216064, 6904275154], #[-1853931382, -3387457196, -1645679728, -1271828243, -1680572218, -13789835369, 1520549462, 1480906371, -214288534, 496637166, 588103711, 3310443398, 3766660116, -407926516, -480841427, -3569060388], #[-2274428936, -10291033438, -4114711154, -9525703926, -4623189035, 1520549462, 8946252997, 11029946314, -2029632259, -2478948943, -2424859879, -3988628965, -3289478857, 5575264913, -189952876, -8158554583], #[-69353842, -7732285249, -1193435125, -8272385107, -4474657591, 1480906371, 11029946314, 1951869273, 510199514, -4517459223, -2714477138, -3568878743, -3968063420, 4875673805, 879841287, -5782558873], #[-2559707101, -5066829934, -3442763655, -2945881840, -111634320, -214288534, -2029632259, 510199514, -1927470907, 4141676931, 514283018, -1115528544, 409263221, -35096537, -852337997, -4725748945], #[774576435, -3344023233, 736572600, -3666670114, -1921893225, 496637166, -2478948943, -4517459223, 4141676931, -1866126590, -1274181277, -1562007228, -888387087, 1901591630, 910584566, -2558057593], #[3798057246, 5641261487, 3222184461, 2148512749, -3821172086, 588103711, -2424859879, -2714477138, 514283018, -1274181277, -12617221259, 1232771065, 200182915, 1688111185, 1128545584, 7310101783], #[751966338, 4538516465, 1096742890, 1815766083, 2624191648, 3310443398, -3988628965, -3568878743, -1115528544, -1562007228, 1232771065, -9451389409, 166580940, -1840033220, -768095372, 3242417346], #[411854149, 1959334177, 876918413, 1601921891, 1995181977, 3766660116, -3289478857, -3968063420, 409263221, -888387087, 200182915, 166580940, -10523963164, -1056281114, -79958654, 1581765503], #[-3326141088, -8209225239, -4125491135, -4859642279, 2015103701, -407926516, 5575264913, 4875673805, -35096537, 1901591630, 1688111185, -1840033220, -1056281114, -9299371540, -735469924, -7838933360], #[-2733932344, -193923180, -1744963557, 387904050, 589216064, -480841427, -189952876, 879841287, -852337997, 910584566, 1128545584, -768095372, -79958654, -735469924, -6116616219, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock2 : Array (Array ℤ) :=
  #[#[-17306989223, 0, 7942755775, 3262711981, 7942755775, -3262711981, 6367506105, -3729130797, -11085283070, 0, -4265301613, 0, 6367506105, 3729130797, -5962949853, 0], #[0, -649833860316, -336964116968, -332337047699, 336964116968, -332337047699, -663075898182, 174687217460, 0, -288646465881, 0, 1247156161062, 663075898182, 174687217460, 0, 3376174386], #[7942755775, -336964116968, -195716697118, -177237040101, 176033156318, -172554478377, -353961802010, 96442480927, 6367506105, -141959584896, 2240432183, 647977216445, 343987796568, 92504630402, 3106852180, 8209107433], #[3262711981, -332337047699, -177237040101, -180840459746, 172554478377, -170037236598, -342168433853, 93931580730, 3729130797, -142708021221, 1389222581, 636150244508, 338230583328, 90108013160, 239346890, 4267073133], #[7942755775, 336964116968, 176033156318, 172554478377, -195716697118, 177237040101, 343987796568, -92504630402, 6367506105, 141959584896, 2240432183, -647977216445, -353961802010, -96442480927, 3106852180, -8209107433], #[-3262711981, -332337047699, -172554478377, -170037236598, 177237040101, -180840459746, -338230583328, 90108013160, -3729130797, -142708021221, -1389222581, 636150244508, 342168433853, 93931580730, -239346890, 4267073133], #[6367506105, -663075898182, -353961802010, -342168433853, 343987796568, -338230583328, -687820779713, 187305535817, 7942755775, -265682834545, 3106852180, 1247438347430, 668137238913, 182622974093, 2240432183, 8209107433], #[-3729130797, 174687217460, 96442480927, 93931580730, -92504630402, 90108013160, 187305535817, -58346313757, -3262711981, 81977457461, -239346890, -349081937578, -182622974093, -47543090609, -1389222581, -4267073133], #[-11085283070, 0, 6367506105, 3729130797, 6367506105, -3729130797, 7942755775, -3262711981, -17306989223, 0, -5962949853, 0, 7942755775, 3262711981, -4265301613, 0], #[0, -288646465881, -141959584896, -142708021221, 141959584896, -142708021221, -265682834545, 81977457461, 0, -70893772391, 0, 467625191405, 265682834545, 81977457461, 0, -3376174386], #[-4265301613, 0, 2240432183, 1389222581, 2240432183, -1389222581, 3106852180, -239346890, -5962949853, 0, -8760233861, 0, 3106852180, 239346890, -1706083397, 0], #[0, 1247156161062, 647977216445, 636150244508, -647977216445, 636150244508, 1247438347430, -349081937578, 0, 467625191405, 0, -2308917966327, -1247438347430, -349081937578, 0, -10000000000], #[6367506105, 663075898182, 343987796568, 338230583328, -353961802010, 342168433853, 668137238913, -182622974093, 7942755775, 265682834545, 3106852180, -1247438347430, -687820779713, -187305535817, 2240432183, -8209107433], #[3729130797, 174687217460, 92504630402, 90108013160, -96442480927, 93931580730, 182622974093, -47543090609, 3262711981, 81977457461, 239346890, -349081937578, -187305535817, -58346313757, 1389222581, -4267073133], #[-5962949853, 0, 3106852180, 239346890, 3106852180, -239346890, 2240432183, -1389222581, -4265301613, 0, -1706083397, 0, 2240432183, 1389222581, -8760233861, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock3 : Array (Array ℤ) :=
  #[#[-15196159572, 4724150575, 4026296720, 1406258803, -6490248543, -8126402605, 381355340, -759569055, 3270098442, 923335604, -32085102, 2825540005, 2203212641, 5598880330, 1837530074, 6592193657], #[4724150575, -14261596548, 4440969311, 8025771185, 2447182507, 12999555744, -8311290676, -4367310332, 825293692, 1603293747, 3914363937, -4156229229, -5351139512, -4926400967, -2689529833, 4917083602], #[4026296720, 4440969311, -5271331382, 7625015124, 6229586881, -2199240873, -7653386114, -1441246584, -5689060397, 1574380849, -2432132547, -6522889543, 3938314853, -5587022135, -3148288014, -2110033851], #[1406258803, 8025771185, 7625015124, 14367295119, 7366365751, -2779853141, -18285423396, -9018164735, -2406782092, 2371036027, -616383198, -10886394422, 5281906690, -7418720072, -370957683, 4660969962], #[-6490248543, 2447182507, 6229586881, 7366365751, -10624489355, -4919935472, -6307884394, -4132202024, 3540427049, 2531558719, 1191815095, -4672213, 2176821085, 4800057274, 283972182, 8088354542], #[-8126402605, 12999555744, -2199240873, -2779853141, -4919935472, -36297089139, 1783900556, 144693806, -114660445, 148349776, -8687425195, 2305930454, 21176073669, 11857491361, 1087690364, -1620921139], #[381355340, -8311290676, -7653386114, -18285423396, -6307884394, 1783900556, 15696639350, 10385764444, -6334297181, -12955194307, -2838900353, 11236323710, -4286535705, 6749813057, 1343009056, -9396106611], #[-759569055, -4367310332, -1441246584, -9018164735, -4132202024, 144693806, 10385764444, -3180490176, -509432797, -8079836360, -3919305603, 6528598744, -1436732513, 4550056635, 1812724132, -3422452418], #[3270098442, 825293692, -5689060397, -2406782092, 3540427049, -114660445, -6334297181, -509432797, -4336088687, 5169076859, -248381264, -4395361905, 1351675170, -3669779425, -1554373133, -5101646113], #[923335604, 1603293747, 1574380849, 2371036027, 2531558719, 148349776, -12955194307, -8079836360, 5169076859, 3060225744, 1850835275, -5271795641, 548438200, -3443857783, 357568801, 387415511], #[-32085102, 3914363937, -2432132547, -616383198, 1191815095, -8687425195, -2838900353, -3919305603, -248381264, 1850835275, -20431720304, 29347739, 15240537003, 5064569782, -449132529, -2363997262], #[2825540005, -4156229229, -6522889543, -10886394422, -4672213, 2305930454, 11236323710, 6528598744, -4395361905, -5271795641, 29347739, -4407458048, -3426820533, -1989595766, 258532740, -7876943906], #[2203212641, -5351139512, 3938314853, 5281906690, 2176821085, 21176073669, -4286535705, -1436732513, 1351675170, 548438200, 15240537003, -3426820533, -29960337040, -12500490363, -663688007, 4291235638], #[5598880330, -4926400967, -5587022135, -7418720072, 4800057274, 11857491361, 6749813057, 4550056635, -3669779425, -3443857783, 5064569782, -1989595766, -12500490363, -15674125021, -456028520, -7045151612], #[1837530074, -2689529833, -3148288014, -370957683, 283972182, 1087690364, 1343009056, 1812724132, -1554373133, 357568801, -449132529, 258532740, -663688007, -456028520, -7649029629, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock4 : Array (Array ℤ) :=
  #[#[-4718158743, -543570241, -1715040145, -434277154, 1108995676, 1514914629, -1042271373, 24900318, 2163487451, 285325236, -2425374249, -296956877, -1219585175, -312748050, -2152053442, 237587861], #[-543570241, 7966899931, 1413213835, -870181447, -4197133227, -4320588426, 5236630608, -7061099286, -5469969477, 1558556642, 225269655, 2722778981, 3159927921, -4022808423, 175630926, 5973557972], #[-1715040145, 1413213835, -3940096889, -2427220126, 1962092650, 1773317265, -2375991787, 990037185, 2139154614, -248030121, -2602045992, 710925262, -2396809287, -207173575, -1071263164, 2005069726], #[-434277154, -870181447, -2427220126, 1297582284, -996254941, -702518529, 3994207657, -6710361174, -460687329, -57020683, -630547643, -597589119, 1352244069, -3664412503, -397464534, -1304501170], #[1108995676, -4197133227, 1962092650, -996254941, -10093546450, -2038649150, -2706304920, 5224939998, -2472745819, -1919644856, 2051085461, -4014473465, -228658341, 2676763563, 379081744, -5264452079], #[1514914629, -4320588426, 1773317265, -702518529, -2038649150, -10968039608, -1491037894, 2211101020, -2692357273, 585662841, 2447595687, -3753721005, -198637719, 1339374101, 684854455, -5608729605], #[-1042271373, 5236630608, -2375991787, 3994207657, -2706304920, -1491037894, 1450299683, -9009772435, -1802652129, 1627064237, -1946169161, 6081602239, -1100385114, -436016170, -476525198, 6002678241], #[24900318, -7061099286, 990037185, -6710361174, 5224939998, 2211101020, -9009772435, 6712016978, 3603384284, -2703353299, 767009394, -8648262945, -1231385957, -1798031913, -369112786, -7997990618], #[2163487451, -5469969477, 2139154614, -460687329, -2472745819, -2692357273, -1802652129, 3603384284, -14090932654, -561675666, 3237143059, -4049558718, -24668309, 2053620428, 851213788, -7577243750], #[285325236, 1558556642, -248030121, -57020683, -1919644856, 585662841, 1627064237, -2703353299, -561675666, -8099893451, -339214597, 1589634446, 679331968, -1547811015, 476843799, 1325775481], #[-2425374249, 225269655, -2602045992, -630547643, 2051085461, 2447595687, -1946169161, 767009394, 3237143059, -339214597, -4766530746, -1617985768, -2004007302, -31523921, -1544101069, 820602807], #[-296956877, 2722778981, 710925262, -597589119, -4014473465, -3753721005, 6081602239, -8648262945, -4049558718, 1589634446, -1617985768, 5809854586, 3301760246, -4875777290, -115312919, 2246917653], #[-1219585175, 3159927921, -2396809287, 1352244069, -228658341, -198637719, -1100385114, -1231385957, -24668309, 679331968, -2004007302, 3301760246, -2344393402, -3287483333, -681493069, 3775757195], #[-312748050, -4022808423, -207173575, -3664412503, 2676763563, 1339374101, -436016170, -1798031913, 2053620428, -1547811015, -31523921, -4875777290, -3287483333, -65562670, -455438942, -4635029714], #[-2152053442, 175630926, -1071263164, -397464534, 379081744, 684854455, -476525198, -369112786, 851213788, 476843799, -1544101069, -115312919, -681493069, -455438942, -5304859590, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock5 : Array (Array ℤ) :=
  #[#[-17942814055, -6681833795, -312212029, 10157008990, -1314624489, 6425303443, 7807062469, 4983385689, -13773652726, 5014165365, 5181171747, -4088674440, 6812186098, -8172452050, 3542882985, 7636903202], #[-6681833795, -16647077289, 844384281, 9908933372, 1272536610, 4394900784, 7285348962, 4469324284, -13356839666, 6541612239, 4863384150, -4446759870, 4805258574, -9036933749, 967760883, 5183999771], #[-312212029, 844384281, -9233132837, -10892596422, 664208535, 7550913898, -4775687464, -4678960852, 4471439614, 2187759187, -6929712442, 2727017287, 4948235528, 2261482621, 1166861096, 0], #[10157008990, 9908933372, -10892596422, 30139418793, -52290290606, -18532386356, 33174191379, 25533207383, 24390742611, -14097823825, 52401650717, -25223181899, -46048110247, -27728167467, -10892596422, -10000000000], #[-1314624489, 1272536610, 664208535, -52290290606, 26128930057, 23233419349, -35225022608, -24354267820, 6589064261, 6857220925, -47256979832, 22250207438, 33210220977, 25102275872, 7204203100, 2071101769], #[6425303443, 4394900784, 7550913898, -18532386356, 23233419349, -15263310112, -19226470302, -15620826475, 281730877, -4891536026, -22512798683, 14090796790, 5309838306, 22771280293, -1061936889, -3051081102], #[7807062469, 7285348962, -4775687464, 33174191379, -35225022608, -19226470302, 15148804230, 18083022754, 14368446650, -11105791185, 35684679823, -17997789343, -34377500621, -17849415467, -8630782479, -7636903202], #[4983385689, 4469324284, -4678960852, 25533207383, -24354267820, -15620826475, 18083022754, 1726127665, 8298401411, -8097388678, 23017318013, -10191767419, -20546561741, -13002676530, -4802337454, -5183999771], #[-13773652726, -13356839666, 4471439614, 24390742611, 6589064261, 281730877, 14368446650, 8298401411, -41897115802, 9527812138, 10656163834, -7117046153, 6392028814, -12731022762, 3193625353, 9293778456], #[5014165365, 6541612239, 2187759187, -14097823825, 6857220925, -4891536026, -11105791185, -8097388678, 9527812138, -11648842145, -11215900987, 6951379455, 28499370, 11551300834, -1293764812, -3691298147], #[5181171747, 4863384150, -6929712442, 52401650717, -47256979832, -22512798683, 35684679823, 23017318013, 10656163834, -11215900987, 29472033269, -22917404615, -31155458217, -32930027051, -5651898181, -9293778456], #[-4088674440, -4446759870, 2727017287, -25223181899, 22250207438, 14090796790, -17997789343, -10191767419, -7117046153, 6951379455, -22917404615, 2865713411, 20935148541, 9645117679, 6208541286, 3691298147], #[6812186098, 4805258574, 4948235528, -46048110247, 33210220977, 5309838306, -34377500621, -20546561741, 6392028814, 28499370, -31155458217, 20935148541, 5762046458, 33444825429, -1591759037, -2071101769], #[-8172452050, -9036933749, 2261482621, -27728167467, 25102275872, 22771280293, -17849415467, -13002676530, -12731022762, 11551300834, -32930027051, 9645117679, 33444825429, -1148839957, 10874333408, 3051081102], #[3542882985, 967760883, 1166861096, -10892596422, 7204203100, -1061936889, -8630782479, -4802337454, 3193625353, -1293764812, -5651898181, 6208541286, -1591759037, 10874333408, -9233132837, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock6 : Array (Array ℤ) :=
  #[#[-6712514054, 2440815737, 1741959783, -483131116, 1459727579, 169828360, 4467672763, -1771616703, -2633533928, -2148813679, -2658159126, 1443325408, -4299069070, -1366888314, -1366083949, -1716480307], #[2440815737, 4044333902, -4035490836, 2152852858, -2850704967, -2895939437, 3125436452, -2010025964, 252622538, -7121162714, 265982586, -1475852206, 333928158, -7494543450, 467410333, -4800337012], #[1741959783, -4035490836, -6704886778, -531315989, -572050172, 3539487199, -8264853762, 3686624840, 2121374126, 9386793515, -2411712527, -14069100055, 3528851257, 8760700685, 561318073, 6737699359], #[-483131116, 2152852858, -531315989, -9021951975, 423992021, 196128026, 4438941722, -2130065049, -1936616151, -6354669910, 1325259574, 4812123734, -2543411979, -4550840855, -693718082, -4896423171], #[1459727579, -2850704967, -572050172, 423992021, -11930869737, 1515245492, -6393116665, 2695073058, 3569990637, 8831399818, -1242525792, -8217733304, 3850397751, 5463432958, 1258446399, 7860705074], #[169828360, -2895939437, 3539487199, 196128026, 1515245492, -7271911159, -4774473188, 1589588045, 295434663, 4961686309, -1507883107, -7305414333, 1303996692, 3479200208, -541636111, 2753337658], #[4467672763, 3125436452, -8264853762, 4438941722, -6393116665, -4774473188, -14661723789, -1307886396, 3028135276, -11878351589, 4733080507, 11134206405, 5147983440, -9437723992, 1942822229, -8699850586], #[-1771616703, -2010025964, 3686624840, -2130065049, 2695073058, 1589588045, -1307886396, -5856277087, 25253323, 2884509776, -2786426310, -7050733433, -702478873, 3850165463, 161457061, 1277161750], #[-2633533928, 252622538, 2121374126, -1936616151, 3569990637, 295434663, 3028135276, 25253323, -7198762927, 993866393, -1452028098, 231875113, -4418756815, -126821386, -3016418271, -264385507], #[-2148813679, -7121162714, 9386793515, -6354669910, 8831399818, 4961686309, -11878351589, 2884509776, 993866393, 13283490346, -4424834300, -15534015268, -679170430, 2971294968, -80889729, 5091133506], #[-2658159126, 265982586, -2411712527, 1325259574, -1242525792, -1507883107, 4733080507, -2786426310, -1452028098, -4424834300, -3700151183, 9426187539, -2607113756, -5172400279, -661390026, -2874114297], #[1443325408, -1475852206, -14069100055, 4812123734, -8217733304, -7305414333, 11134206405, -7050733433, 231875113, -15534015268, 9426187539, 26893453205, -724661167, -19917633896, 775900062, -9578072197], #[-4299069070, 333928158, 3528851257, -2543411979, 3850397751, 1303996692, 5147983440, -702478873, -4418756815, -679170430, -2607113756, -724661167, -8846325967, 1968223861, -2355966840, -1043573736], #[-1366888314, -7494543450, 8760700685, -4550840855, 5463432958, 3479200208, -9437723992, 3850165463, -126821386, 2971294968, -5172400279, -19917633896, 1968223861, 11815557028, -88523533, 153199465], #[-1366083949, 467410333, 561318073, -693718082, 1258446399, -541636111, 1942822229, 161457061, -3016418271, -80889729, -661390026, 775900062, -2355966840, -88523533, -6362727615, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock7 : Array (Array ℤ) :=
  #[#[3075535256, -3292740481, -1215858274, 5905271743, -4831075236, -5459325081, -2452594335, 1951524213, 1836275838, -1104962986, -3522105937, 7895392093, -2419620779, -920329718, -470556533, 4974829782], #[-3292740481, -4483177736, -1380161346, -2592502746, 2512595912, 2544982221, 2045194951, -1168567605, 1451628730, -3522164648, -1885924511, -3895868335, 1588624960, 834317978, -1039218215, -2282980871], #[-1215858274, -1380161346, -6033851405, -1053981224, 1371011181, 2974819756, 3566587857, -356314048, -1430411543, -509984173, -3751939276, -1425956655, 164510851, 2055813558, -2670049392, 304235869], #[5905271743, -2592502746, -1053981224, 10161610056, -6177200205, -8488173770, -6956837662, 2732660636, 11126509220, -5397849954, 100851187, 2666911784, -3006874631, -3582822960, 62261572, 5499833045], #[-4831075236, 2512595912, 1371011181, -6177200205, 1475099655, 8702901482, 1222030320, -3466269331, -10786889835, 5228554344, 4460772158, -7655467511, -3285140557, -4417201665, 374192314, -5272086975], #[-5459325081, 2544982221, 2974819756, -8488173770, 8702901482, 3928376883, -204096725, -2822620664, -11268145471, 4893020876, 6930687745, -8358051154, -2892780711, -9594775652, 1215939005, -7897241261], #[-2452594335, 2045194951, 3566587857, -6956837662, 1222030320, -204096725, -14738388008, 593634417, -6069171794, 3273520447, 5528171059, -3765209317, 1560416264, -2902905312, 1382948637, -7916699199], #[1951524213, -1168567605, -356314048, 2732660636, -3466269331, -2822620664, 593634417, -7500572468, 4009974849, -2110821470, -1677431880, 1882343974, -1335550645, 1068263512, 280432424, 2080685913], #[1836275838, 1451628730, -1430411543, 11126509220, -10786889835, -11268145471, -6069171794, 4009974849, 18503291845, -10235105058, -4964067661, 16333347582, -6674773116, -2472369168, -414253734, 8945840684], #[-1104962986, -3522164648, -509984173, -5397849954, 5228554344, 4893020876, 3273520447, -2110821470, -10235105058, -1430359784, 351618474, -8132618216, 3624461042, 1251012479, -628102090, -4449780716], #[-3522105937, -1885924511, -3751939276, 100851187, 4460772158, 6930687745, 5528171059, -1677431880, -4964067661, 351618474, -7104394691, -5782085117, 1533719639, 3236575942, -2180155291, 1274291841], #[7895392093, -3895868335, -1425956655, 2666911784, -7655467511, -8358051154, -3765209317, 1882343974, 16333347582, -8132618216, -5782085117, 8475177480, -4764023391, -1606055919, -835997684, 1031839615], #[-2419620779, 1588624960, 164510851, -3006874631, -3285140557, -2892780711, 1560416264, -1335550645, -6674773116, 3624461042, 1533719639, -4764023391, -759875798, 4475731375, -119236505, -2310412001], #[-920329718, 834317978, 2055813558, -3582822960, -4417201665, -9594775652, -2902905312, 1068263512, -2472369168, 1251012479, 3236575942, -1606055919, 4475731375, -2352295163, 944684988, -3982355725], #[-470556533, -1039218215, -2670049392, 62261572, 374192314, 1215939005, 1382948637, 280432424, -414253734, -628102090, -2180155291, -835997684, -119236505, 944684988, -5902889496, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock8 : Array (Array ℤ) :=
  #[#[17830097812, -198015587, -14967598938, 29993620, -6105856079, -12130859785, 3746579593, 19005742497, 2651759869, -14824193426, -7401719742, 3682994761, -6773771625, 13968225645, 1020509109, 9533887725], #[-198015587, -7276493352, -29993620, -160356355, 226707616, 55358248, -2226033983, -553520979, 1759578198, 1043402468, 289878327, 52289348, 1314966441, -4114395107, -1137087392, -953715730], #[-14967598938, -29993620, 17830097812, 198015587, 2651759869, 14824193426, 3746579593, -19005742497, -6105856079, 12130859785, -6773771625, -13968225645, -7401719742, -3682994761, 1020509109, -9533887725], #[29993620, -160356355, 198015587, -7276493352, -1759578198, 1043402468, 2226033983, -553520979, -226707616, 55358248, -1314966441, -4114395107, -289878327, 52289348, 1137087392, -953715730], #[-6105856079, 226707616, 2651759869, -1759578198, -9489376054, 3711308699, -423514227, -7276454710, 2060690585, 4176147847, 2582587787, -1044288930, -1062496064, -1571126770, -213795817, -3537284445], #[-12130859785, 55358248, 14824193426, 1043402468, 3711308699, -851681204, 543388414, -15243679407, -4176147847, 6080075090, 571501554, -4747613882, -3474041623, -3662498455, 130657161, -7326637141], #[3746579593, -2226033983, 3746579593, 2226033983, -423514227, 543388414, -9869428289, 0, -423514227, -543388414, -1499330826, 2099417612, -1499330826, -2099417612, -3778040792, 0], #[19005742497, -553520979, -19005742497, -553520979, -7276454710, -15243679407, 0, 17820070674, 7276454710, -15243679407, -9199697698, 4279714728, 9199697698, 4279714728, 0, 4785099359], #[2651759869, 1759578198, -6105856079, -226707616, 2060690585, -4176147847, -423514227, 7276454710, -9489376054, -3711308699, -1062496064, 1571126770, 2582587787, 1044288930, -213795817, 3537284445], #[-14824193426, 1043402468, 12130859785, 55358248, 4176147847, 6080075090, -543388414, -15243679407, -3711308699, -851681204, 3474041623, -3662498455, -571501554, -4747613882, -130657161, -7326637141], #[-7401719742, 289878327, -6773771625, -1314966441, 2582587787, 571501554, -1499330826, -9199697698, -1062496064, 3474041623, 5802204155, 4053047972, -1054873326, -2254555058, -592600361, -4380749721], #[3682994761, 52289348, -13968225645, -4114395107, -1044288930, -4747613882, 2099417612, 4279714728, 1571126770, -3662498455, 4053047972, -1994912467, 2254555058, 1075219026, 1351372401, 887803191], #[-6773771625, 1314966441, -7401719742, -289878327, -1062496064, -3474041623, -1499330826, 9199697698, 2582587787, -571501554, -1054873326, 2254555058, 5802204155, -4053047972, -592600361, 4380749721], #[13968225645, -4114395107, -3682994761, 52289348, -1571126770, -3662498455, -2099417612, 4279714728, 1044288930, -4747613882, -2254555058, 1075219026, -4053047972, -1994912467, -1351372401, 887803191], #[1020509109, -1137087392, 1020509109, 1137087392, -213795817, 130657161, -3778040792, 0, -213795817, -130657161, -592600361, 1351372401, -592600361, -1351372401, -6650185071, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock9 : Array (Array ℤ) :=
  #[#[11678282351, 0, -8484843248, -5031852106, -8484843248, 5031852106, 12554398754, 8029662278, -15079142597, -3963282291, -15079142597, 3963282291, 12554398754, -8029662278, 340891831, 0], #[0, -8617924908, -452331950, -3725551066, 452331950, -3725551066, -6933511143, -1617076337, 251372104, 1562382983, -251372104, 1562382983, 6933511143, -1617076337, 0, -6178413750], #[-8484843248, -452331950, -9138500209, 1191091906, 8069318548, -3420740800, -13785015084, -6440456200, 6524312875, 1226759626, 6434657084, -482550638, 765059677, 1898939200, -384989642, -6479288855], #[-5031852106, -3725551066, 1191091906, -9288108460, 3420740800, -2914360053, -8134994341, -2639594542, 1636831902, 2674502338, -399115401, 1356148979, 7347565617, -2180365231, -30268377, -6717328036], #[-8484843248, 452331950, 8069318548, 3420740800, -9138500209, -1191091906, 765059677, -1898939200, 6434657084, 482550638, 6524312875, -1226759626, -13785015084, 6440456200, -384989642, 6479288855], #[5031852106, -3725551066, -3420740800, -2914360053, -1191091906, -9288108460, -7347565617, -2180365231, 399115401, 1356148979, -1636831902, 2674502338, 8134994341, -2639594542, 30268377, -6717328036], #[12554398754, -6933511143, -13785015084, -8134994341, 765059677, -7347565617, -10198234799, 5933843873, -8255907526, 4254427368, 14443571658, -902210666, -4460795658, 9313956498, -1063077023, -3816054027], #[8029662278, -1617076337, -6440456200, -2639594542, -1898939200, -2180365231, 5933843873, -1288655608, -5677370197, -2089054340, 7996764765, -2267623042, -9313956498, 5887558813, 1370451179, 3805189713], #[-15079142597, 251372104, 6524312875, 1636831902, 6434657084, 399115401, -8255907526, -5677370197, -6084187627, -1117578889, -8136835218, 2944511738, 14443571658, -7996764765, 153531351, -9559882705], #[-3963282291, 1562382983, 1226759626, 2674502338, 482550638, 1356148979, 4254427368, -2089054340, -1117578889, -10200011255, -2944511738, -35000463, 902210666, -2267623042, 1159424620, 1001345198], #[-15079142597, -251372104, 6434657084, -399115401, 6524312875, -1636831902, 14443571658, 7996764765, -8136835218, -2944511738, -6084187627, 1117578889, -8255907526, 5677370197, 153531351, 9559882705], #[3963282291, 1562382983, -482550638, 1356148979, -1226759626, 2674502338, -902210666, -2267623042, 2944511738, -35000463, 1117578889, -10200011255, -4254427368, -2089054340, -1159424620, 1001345198], #[12554398754, 6933511143, 765059677, 7347565617, -13785015084, 8134994341, -4460795658, -9313956498, 14443571658, 902210666, -8255907526, -4254427368, -10198234799, -5933843873, -1063077023, 3816054027], #[-8029662278, -1617076337, 1898939200, -2180365231, 6440456200, -2639594542, 9313956498, 5887558813, -7996764765, -2267623042, 5677370197, -2089054340, -5933843873, -1288655608, -1370451179, 3805189713], #[340891831, 0, -384989642, -30268377, -384989642, 30268377, -1063077023, 1370451179, 153531351, 1159424620, 153531351, -1159424620, -1063077023, -1370451179, -7751821202, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock10 : Array (Array ℤ) :=
  #[#[43673911250, -43448750784, -30527246072, 26743956568, -7313756806, 1409215660, 10330313226, 19347880983, -15040172731, -15769140459, 1397962854, 18850565527, -10870035736, 34183079, -1650975985, 7167910574], #[-43448750784, 29539550510, 24323251003, -27017397447, 6756639755, -1698410093, -7294810786, -14362679690, 14615049838, 12983671761, -1985294701, -14616457670, 6209569862, -1098115943, 824345812, -6269838572], #[-30527246072, 24323251003, 14347864304, -20107796549, 3794007039, -1689768181, -2984664423, -6469182404, 9137684965, 5979871762, 2457298579, 3390657351, -6983288767, -2800055659, 758344375, 2626977322], #[26743956568, -27017397447, -20107796549, 6826730398, -2015380656, 594349112, 8920126834, 10354475472, -6166583317, -5101444470, -3792500236, 1911505746, -1657137763, 133939499, -1924684880, -2297841690], #[-7313756806, 6756639755, 3794007039, -2015380656, 3815993585, 3729839882, -2429888917, -3894958747, 2357076099, 855101633, -2216363433, -9017521345, -7992851753, -1097749639, -14215814, -4684029118], #[1409215660, -1698410093, -1689768181, 594349112, 3729839882, -6173157992, -62796838, 565550203, -480690928, 81756699, 3221945588, 988710916, -7726795706, -4239201565, 1599050522, 119597279], #[10330313226, -7294810786, -2984664423, 8920126834, -2429888917, -62796838, -12194508883, 1688868179, -4139529729, -5062355779, 5376744541, 10180666051, -5049526224, -343766555, 1091060409, 8025931106], #[19347880983, -14362679690, -6469182404, 10354475472, -3894958747, 565550203, 1688868179, -2952052197, -5926976010, -7928282755, 1369075817, 7988811486, -5146587197, -82055675, -968120620, 3583766844], #[-15040172731, 14615049838, 9137684965, -6166583317, 2357076099, -480690928, -4139529729, -5926976010, -4181333724, 3035672289, -582219466, -6565625856, 2048144393, -994733089, 400350193, -2483887074], #[-15769140459, 12983671761, 5979871762, -5101444470, 855101633, 81756699, -5062355779, -7928282755, 3035672289, -3165851324, -4400739150, -17813553372, 15474839985, 2512258751, -113250280, -8431444711], #[1397962854, -1985294701, 2457298579, -3792500236, -2216363433, 3221945588, 5376744541, 1369075817, -582219466, -4400739150, -7890474609, 4010053127, -5355200994, 835623573, -3187747472, -741835983], #[18850565527, -14616457670, 3390657351, 1911505746, -9017521345, 988710916, 10180666051, 7988811486, -6565625856, -17813553372, 4010053127, 18455791312, -20688705452, -2288350630, -160089403, 4626457787], #[-10870035736, 6209569862, -6983288767, -1657137763, -7992851753, -7726795706, -5049526224, -5146587197, 2048144393, 15474839985, -5355200994, -20688705452, 24926964807, 3623749442, -724205725, -9911066828], #[34183079, -1098115943, -2800055659, 133939499, -1097749639, -4239201565, -343766555, -82055675, -994733089, 2512258751, 835623573, -2288350630, 3623749442, -6269171374, 742748848, -1330696938], #[-1650975985, 824345812, 758344375, -1924684880, -14215814, 1599050522, 1091060409, -968120620, 400350193, -113250280, -3187747472, -160089403, -724205725, 742748848, -6672609981, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock11 : Array (Array ℤ) :=
  #[#[-17711601136, -2632590223, 1243478185, -4680719317, -666570185, 4279302130, 364003831, 2516291066, 2498726076, -2546749912, 2029528617, -4800936489, 1597808915, 424475209, 644625697, -7440927536], #[-2632590223, -7322102801, 581283893, -565682005, 284894270, -1586446446, 121033277, -914433419, 424789923, -98576559, 632861774, -387214057, 133119867, -335102023, 454607220, -1209557310], #[1243478185, 581283893, -3866094090, -141280461, -645033485, 48905276, -772697702, -75783913, -1331077924, -131009710, -1823675995, -40071371, -988907628, -160644281, -1815991362, 81399433], #[-4680719317, -565682005, -141280461, 6513155134, 2162185479, -6489526600, 1418679305, -4110055069, 309657856, 304150335, 52196928, 2700552156, 793429874, -1930444308, 85850335, 6422149643], #[-666570185, 284894270, -645033485, 2162185479, -3227792457, -4628483867, -1507872019, -585452982, -1208901917, 2230077520, -878393778, 2571788727, -1395757241, 1132388340, -469678918, 3167397487], #[4279302130, -1586446446, 48905276, -6489526600, -4628483867, 8942838250, -807953945, -402883292, 569986192, -7324667504, 235383058, -7859931806, 414004560, -4764507438, -111143403, -9485124836], #[364003831, 121033277, -772697702, 1418679305, -1507872019, -807953945, -3255966915, -1793842610, -1423078636, 1255019175, -1045367634, 1632576342, -1782773959, 285846900, -576246966, 2111358443], #[2516291066, -914433419, -75783913, -4110055069, -585452982, -402883292, -1793842610, 1453810704, 167842690, -4492697860, 14513690, -4929629889, -85370385, -2669817847, -158197556, -6065706672], #[2498726076, 424789923, -1331077924, 309657856, -1208901917, 569986192, -1423078636, 167842690, -3738519885, -816057544, -1912693116, 147393319, -1900643515, -208777139, -983811083, 594835297], #[-2546749912, -98576559, -131009710, 304150335, 2230077520, -7324667504, 1255019175, -4492697860, -816057544, 2614620729, -196987781, 774232634, 317921831, -1680368536, -112213579, 96693239], #[2029528617, 632861774, -1823675995, 52196928, -878393778, 235383058, -1045367634, 14513690, -1912693116, -196987781, -3745957522, -344262116, -1353263033, -154030317, -1270177538, 239675236], #[-4800936489, -387214057, -40071371, 2700552156, 2571788727, -7859931806, 1632576342, -4929629889, 147393319, 774232634, -344262116, 5109307212, 812624237, -2190395445, 20887350, 3216920805], #[1597808915, 133119867, -988907628, 793429874, -1395757241, 414004560, -1782773959, -85370385, -1900643515, 317921831, -1353263033, 812624237, -3435614658, -1139468344, -740848881, 1246261640], #[424475209, -335102023, -160644281, -1930444308, 1132388340, -4764507438, 285846900, -2669817847, -208777139, -1680368536, -154030317, -2190395445, -1139468344, 595260729, -179790368, -2975374868], #[644625697, 454607220, -1815991362, 85850335, -469678918, -111143403, -576246966, -158197556, -983811083, -112213579, -1270177538, 20887350, -740848881, -179790368, -4787870950, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock12 : Array (Array ℤ) :=
  #[#[-8615869748, -1541224431, -887417901, -4097127037, -6716539698, -4049519058, -1772483891, -5819856841, 6797152159, 11517538536, -6799020992, 9209977616, 7697056579, -1069629788, 297123491, 4150158995], #[-1541224431, -4429443136, -1650521682, 6758580740, 3123330875, 1098578563, 13443342043, 14609476159, -7818862789, -8770161706, 12093258874, -14091217936, -13130342768, -807192470, -4518980121, 4368620215], #[-887417901, -1650521682, -11251811574, 8472301104, -1534922423, 1857491529, -1564179335, -3406011556, -8061402091, -1743812622, 10500266563, -5875926741, 2785879496, 3006673413, 13587265, 660193444], #[-4097127037, 6758580740, 8472301104, -8579527643, 14507925105, 294418444, -27245599667, -27718487822, -6526920131, -13602574643, -13973688625, 19486188253, 22965387958, 3684581130, 5897721294, -9676821540], #[-6716539698, 3123330875, -1534922423, 14507925105, -8373570098, 2027546724, 13493330761, 10795517203, -13816999559, -10233847182, 15781957409, -10774024992, -6832113213, 540407936, -2001143179, 9986855670], #[-4049519058, 1098578563, 1857491529, 294418444, 2027546724, -8783532694, -2906661314, -3770952510, 799741600, -1622653660, -1387627620, 2920043242, 3608211392, 376654788, 50816748, 512556172], #[-1772483891, 13443342043, -1564179335, -27245599667, 13493330761, -2906661314, -3370307879, 15058126747, 19757485754, 5886585402, -16867807367, -6712025679, -19418691643, -2105281844, -257346400, -4581514314], #[-5819856841, 14609476159, -3406011556, -27718487822, 10795517203, -3770952510, 15058126747, 18098364453, 21678476874, 10302430144, -15238985716, -9000725318, -23616704965, -8014410764, 549438254, 4505694341], #[6797152159, -7818862789, -8061402091, -6526920131, -13816999559, 799741600, 19757485754, 21678476874, 5303551349, 15496846587, 4726006867, -14333514006, -19631398208, -4561167883, -5074396271, 4734600252], #[11517538536, -8770161706, -1743812622, -13602574643, -10233847182, -1622653660, 5886585402, 10302430144, 15496846587, 8722107433, -5792842513, -5702696222, -12186485711, -3671001422, -2943982497, -4344550076], #[-6799020992, 12093258874, 10500266563, -13973688625, 15781957409, -1387627620, -16867807367, -15238985716, 4726006867, -5792842513, -34875259716, 24518737556, 12909168804, -5471205374, 4624688433, -5252353418], #[9209977616, -14091217936, -5875926741, 19486188253, -10774024992, 2920043242, -6712025679, -9000725318, -14333514006, -5702696222, 24518737556, -18092115249, 4877327981, 8951689915, -910551736, -5528833316], #[7697056579, -13130342768, 2785879496, 22965387958, -6832113213, 3608211392, -19418691643, -23616704965, -19631398208, -12186485711, 12909168804, 4877327981, 11102582742, 7784665484, 1387515444, -9697940629], #[-1069629788, -807192470, 3006673413, 3684581130, 540407936, 376654788, -2105281844, -8014410764, -4561167883, -3671001422, -5471205374, 8951689915, 7784665484, -10356986974, 1875538057, 163334203], #[297123491, -4518980121, 13587265, 5897721294, -2001143179, 50816748, -257346400, 549438254, -5074396271, -2943982497, 4624688433, -910551736, 1387515444, 1875538057, -8990028784, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock13 : Array (Array ℤ) :=
  #[#[3398928120, 498238362, -9478419300, 522820212, 492541590, -4323674839, -1779326742, 498238362, -5329943069, 522820212, 1101838906, 8112404425, 1101838906, -1085868055, 492541590, 4744978678], #[498238362, -7764321193, 1050032879, -2769747251, 1172653291, -2100065758, -498238362, 273949556, -1050032879, 156506833, -2131306199, 1600077268, 2131306199, 603600544, -1172653291, 0], #[-9478419300, 1050032879, 28752586559, 1101838906, -1101838906, -9112105939, -5329943069, 1050032879, -19640480620, 1101838906, -1050032879, 23121460316, -1050032879, -8313097947, -1101838906, 10000000000], #[522820212, -2769747251, 1101838906, -6213095248, 766841949, -2203677812, -522820212, 156506833, -1101838906, 44930299, -1172653291, 1015361801, 1172653291, -30278622, -766841949, 0], #[492541590, 1172653291, -1101838906, 766841949, -6213095248, 0, 492541590, -1172653291, -1101838906, -766841949, 156506833, 0, -2769747251, 0, 44930299, 0], #[-4323674839, -2100065758, -9112105939, -2203677812, 0, 18224211878, 4323674839, -2100065758, 9112105939, -2203677812, 0, -19132037209, 0, -10484687530, 0, -10000000000], #[-1779326742, -498238362, -5329943069, -522820212, 492541590, 4323674839, 3398928120, -498238362, -9478419300, -522820212, 1101838906, -8112404425, 1101838906, 1085868055, 492541590, -4744978678], #[498238362, 273949556, 1050032879, 156506833, -1172653291, -2100065758, -498238362, -7764321193, -1050032879, -2769747251, 2131306199, 1600077268, -2131306199, 603600544, 1172653291, 0], #[-5329943069, -1050032879, -19640480620, -1101838906, -1101838906, 9112105939, -9478419300, -1050032879, 28752586559, -1101838906, -1050032879, -23121460316, -1050032879, 8313097947, -1101838906, -10000000000], #[522820212, 156506833, 1101838906, 44930299, -766841949, -2203677812, -522820212, -2769747251, -1101838906, -6213095248, 1172653291, 1015361801, -1172653291, -30278622, 766841949, 0], #[1101838906, -2131306199, -1050032879, -1172653291, 156506833, 0, 1101838906, 2131306199, -1050032879, 1172653291, -7764321193, 0, 273949556, 0, -2769747251, 0], #[8112404425, 1600077268, 23121460316, 1015361801, 0, -19132037209, -8112404425, 1600077268, -23121460316, 1015361801, 0, 18867501489, 0, -10221363741, 0, 4744978678], #[1101838906, 2131306199, -1050032879, 1172653291, -2769747251, 0, 1101838906, -2131306199, -1050032879, -1172653291, 273949556, 0, -7764321193, 0, 156506833, 0], #[-1085868055, 603600544, -8313097947, -30278622, 0, -10484687530, 1085868055, 603600544, 8313097947, -30278622, 0, -10221363741, 0, 4814428749, 0, -4744978678], #[492541590, -1172653291, -1101838906, -766841949, 44930299, 0, 492541590, 1172653291, -1101838906, 766841949, -2769747251, 0, 156506833, 0, -6213095248, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock14 : Array (Array ℤ) :=
  #[#[-13166666667, 0, -5988452976, 5988452976, 3321786309, -3321786309, 5833333333, 0, 4655119643, 4655119643, 0, 7333333333, -4655119643, -4655119643, 0, 10000000000], #[0, 10000000000, -13535533906, -13535533906, -6464466094, -6464466094, 0, 20000000000, 6464466094, -6464466094, 12500000000, 0, 13535533906, -13535533906, -12500000000, 0], #[-5988452976, -13535533906, -2161559042, 12161559042, 12552083333, 7447916667, 4655119643, -6464466094, 10119892375, -2380107625, -13535533906, 6518783062, -9177083333, 3322916667, -6464466094, 7071067812], #[5988452976, -13535533906, 12161559042, -2161559042, 7447916667, 12552083333, -4655119643, -6464466094, 2380107625, -10119892375, -13535533906, -6518783062, -3322916667, 9177083333, -6464466094, -7071067812], #[3321786309, -6464466094, 12552083333, 7447916667, -275940958, 10275940958, -4655119643, -13535533906, -9177083333, 3322916667, -6464466094, -3852116395, 8234274292, -4265725708, -13535533906, -7071067812], #[-3321786309, -6464466094, 7447916667, 12552083333, 10275940958, -275940958, 4655119643, -13535533906, -3322916667, 9177083333, -6464466094, 3852116395, 4265725708, -8234274292, -13535533906, 7071067812], #[5833333333, 0, 4655119643, -4655119643, -4655119643, 4655119643, -13166666667, 0, -5988452976, -5988452976, 0, -7333333333, 3321786309, 3321786309, 0, -10000000000], #[0, 20000000000, -6464466094, -6464466094, -13535533906, -13535533906, 0, 10000000000, 13535533906, -13535533906, -12500000000, 0, 6464466094, -6464466094, 12500000000, 0], #[4655119643, 6464466094, 10119892375, 2380107625, -9177083333, -3322916667, -5988452976, 13535533906, -2161559042, -12161559042, -13535533906, -6518783062, 12552083333, -7447916667, -6464466094, -7071067812], #[4655119643, -6464466094, -2380107625, -10119892375, 3322916667, 9177083333, -5988452976, -13535533906, -12161559042, -2161559042, 13535533906, -6518783062, -7447916667, 12552083333, 6464466094, -7071067812], #[0, 12500000000, -13535533906, -13535533906, -6464466094, -6464466094, 0, -12500000000, -13535533906, 13535533906, 10000000000, 0, -6464466094, 6464466094, 20000000000, 0], #[7333333333, 0, 6518783062, -6518783062, -3852116395, 3852116395, -7333333333, 0, -6518783062, -6518783062, 0, -14666666667, 3852116395, 3852116395, 0, -10000000000], #[-4655119643, 13535533906, -9177083333, -3322916667, 8234274292, 4265725708, 3321786309, 6464466094, 12552083333, -7447916667, -6464466094, 3852116395, -275940958, -10275940958, -13535533906, 7071067812], #[-4655119643, -13535533906, 3322916667, 9177083333, -4265725708, -8234274292, 3321786309, -6464466094, -7447916667, 12552083333, 6464466094, 3852116395, -10275940958, -275940958, 13535533906, 7071067812], #[0, -12500000000, -6464466094, -6464466094, -13535533906, -13535533906, 0, 12500000000, -6464466094, 6464466094, 20000000000, 0, -13535533906, 13535533906, 10000000000, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock15 : Array (Array ℤ) :=
  #[#[-5674003142, 0, -1256792561, 0, -2981483094, 0, -1865077155, 0, 3049450127, 264984631, 3049450127, -264984631, -2622828714, 0, -1698715588, 0], #[0, 7020776080, 0, -11940562861, 0, -926642233, 0, -6636234463, -6717619045, 832727335, 6717619045, 832727335, 0, 2813340224, 0, 1996131416], #[-1256792561, 0, -5387439667, 0, -1698715588, 0, -2208859690, 0, 998241482, -420257858, 998241482, 420257858, -842046425, 0, -602629033, 0], #[0, -11940562861, 0, 16050830770, 0, -8736606105, 0, 238989564, 6485480772, -3192049150, -6485480772, -3192049150, 0, -9228553068, 0, -10000000000], #[-2981483094, 0, -1698715588, 0, -5674003142, 0, -2622828714, 0, 3049450127, -264984631, 3049450127, 264984631, -1865077155, 0, -1256792561, 0], #[0, -926642233, 0, -8736606105, 0, 2893341423, 0, -4182065642, -1637174777, 195552376, 1637174777, 195552376, 0, -1435263610, 0, -1996131416], #[-1865077155, 0, -2208859690, 0, -2622828714, 0, -4894312966, 0, 1823908923, -457388541, 1823908923, 457388541, -1214692896, 0, -842046425, 0], #[0, -6636234463, 0, 238989564, 0, -4182065642, 0, 2988473799, 3046531746, -1490331275, -3046531746, -1490331275, 0, -5326975851, 0, -5898475144], #[3049450127, -6717619045, 998241482, 6485480772, 3049450127, -1637174777, 1823908923, 3046531746, -16459657039, -1289775818, -5283544023, -1289775818, 1823908923, -6678844746, 998241482, -8081177684], #[264984631, 832727335, -420257858, -3192049150, -264984631, 195552376, -457388541, -1490331275, -1289775818, -6788543520, 1289775818, 50153253, 457388541, 392490981, 420257858, 0], #[3049450127, 6717619045, 998241482, -6485480772, 3049450127, 1637174777, 1823908923, -3046531746, -5283544023, 1289775818, -16459657039, 1289775818, 1823908923, 6678844746, 998241482, 8081177684], #[-264984631, 832727335, 420257858, -3192049150, 264984631, 195552376, 457388541, -1490331275, -1289775818, 50153253, 1289775818, -6788543520, -457388541, 392490981, -420257858, 0], #[-2622828714, 0, -842046425, 0, -1865077155, 0, -1214692896, 0, 1823908923, 457388541, 1823908923, -457388541, -4894312966, 0, -2208859690, 0], #[0, 2813340224, 0, -9228553068, 0, -1435263610, 0, -5326975851, -6678844746, 392490981, 6678844746, 392490981, 0, 8290945487, 0, 5898475144], #[-1698715588, 0, -602629033, 0, -1256792561, 0, -842046425, 0, 998241482, 420257858, 998241482, -420257858, -2208859690, 0, -5387439667, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock16 : Array (Array ℤ) :=
  #[#[-14762449354, 2164440003, 3226731784, 2466884208, 4687370954, -1114044870, 2766617399, -5108299795, -8673875583, 381200076, 2362604670, 11807205, -2484125859, -6620301650, 2877125988, -7818314825], #[2164440003, -15779255081, -2466884208, -1605475679, -4541442113, -131453921, -4106547001, 5315965883, 8389924804, 4478406228, -4874639561, -3759415931, 3394796620, 7716126519, 2040351454, 6234898019], #[3226731784, -2466884208, -14762449354, -2164440003, -8673875583, -381200076, -2484125859, 6620301650, 4687370954, 1114044870, 2362604670, -11807205, 2766617399, 5108299795, 2877125988, 7818314825], #[2466884208, -1605475679, -2164440003, -15779255081, -8389924804, 4478406228, -3394796620, 7716126519, 4541442113, -131453921, 4874639561, -3759415931, 4106547001, 5315965883, -2040351454, 6234898019], #[4687370954, -4541442113, -8673875583, -8389924804, -24504014276, 1344561060, -6774673667, 16783157155, 10448737557, 414508713, 5754844340, -8262718147, 7835829612, 12401137257, 1225781062, 9749279122], #[-1114044870, -131453921, -381200076, 4478406228, 1344561060, -13302545644, 3700957067, -293005932, -414508713, -609816124, -2169418696, -1864088502, -860235674, -502705444, -106110098, -2225209340], #[2766617399, -4106547001, -2484125859, -3394796620, -6774673667, 3700957067, -16617464941, 6400817344, 7835829612, 860235674, -1867449009, -6620930782, 7732268754, 7499101709, -591002289, 4338837391], #[-5108299795, 5315965883, 6620301650, 7716126519, 16783157155, -293005932, 6400817344, -25439032608, -12401137257, -502705444, -3909157412, 9998504434, -7499101709, -15805541531, -886579975, -9009688679], #[-8673875583, 8389924804, 4687370954, 4541442113, 10448737557, -414508713, 7835829612, -12401137257, -24504014276, -1344561060, 5754844340, 8262718147, -6774673667, -16783157155, 1225781062, -9749279122], #[381200076, 4478406228, 1114044870, -131453921, 414508713, -609816124, 860235674, -502705444, -1344561060, -13302545644, 2169418696, -1864088502, -3700957067, -293005932, 106110098, -2225209340], #[2362604670, -4874639561, 2362604670, 4874639561, 5754844340, -2169418696, -1867449009, -3909157412, 5754844340, 2169418696, -18750000000, 0, -1867449009, 3909157412, -3750000000, 0], #[11807205, -3759415931, -11807205, -3759415931, -8262718147, -1864088502, -6620930782, 9998504434, 8262718147, -1864088502, 0, -18750000000, 6620930782, 9998504434, 0, 0], #[-2484125859, 3394796620, 2766617399, 4106547001, 7835829612, -860235674, 7732268754, -7499101709, -6774673667, -3700957067, -1867449009, 6620930782, -16617464941, -6400817344, -591002289, -4338837391], #[-6620301650, 7716126519, 5108299795, 5315965883, 12401137257, -502705444, 7499101709, -15805541531, -16783157155, -293005932, 3909157412, 9998504434, -6400817344, -25439032608, 886579975, -9009688679], #[2877125988, 2040351454, 2877125988, -2040351454, 1225781062, -106110098, -591002289, -886579975, 1225781062, 106110098, -3750000000, 0, -591002289, 886579975, -13273809524, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock17 : Array (Array ℤ) :=
  #[#[-2980129882, 0, -1023435496, 0, -665600658, 0, -809261047, 0, -1481276786, 0, -554225349, 0, -1417542970, 0, -1068527812, 0], #[0, 4490699081, 0, -658043522, 0, -4524069501, 0, -2555473945, 0, 2622632593, 0, -6765375106, 0, 1338237977, 0, 3948607577], #[-1023435496, 0, -2835185893, 0, -1039469271, 0, -1417542970, 0, -811550197, 0, -814162351, 0, -1398197880, 0, -660455942, 0], #[0, -658043522, 0, 1084593272, 0, -3532719193, 0, -1701791370, 0, -654003307, 0, -5470433099, 0, -368299304, 0, -1300696523], #[-665600658, 0, -1039469271, 0, -3359634225, 0, -1481276786, 0, -559668076, 0, -1609354800, 0, -811550197, 0, -473445987, 0], #[0, -4524069501, 0, -3532719193, 0, 1681305700, 0, -2023267711, 0, -3853111198, 0, -180434780, 0, -4329565916, 0, -6761862600], #[-809261047, 0, -1417542970, 0, -1481276786, 0, -2980129882, 0, -665600658, 0, -1068527812, 0, -1023435496, 0, -554225349, 0], #[0, -2555473945, 0, -1701791370, 0, -2023267711, 0, 428009743, 0, -2212745885, 0, -3523541324, 0, -2359797086, 0, -3948607577], #[-1481276786, 0, -811550197, 0, -559668076, 0, -665600658, 0, -3359634225, 0, -473445987, 0, -1039469271, 0, -1609354800, 0], #[0, 2622632593, 0, -654003307, 0, -3853111198, 0, -2212745885, 0, 5679192674, 0, -5731970145, 0, 911867868, 0, 6761862600], #[-554225349, 0, -814162351, 0, -1609354800, 0, -1068527812, 0, -473445987, 0, -4414335714, 0, -660455942, 0, -405492045, 0], #[0, -6765375106, 0, -5470433099, 0, -180434780, 0, -3523541324, 0, -5731970145, 0, 8210068279, 0, -6538313825, 0, -10000000000], #[-1417542970, 0, -1398197880, 0, -811550197, 0, -1023435496, 0, -1039469271, 0, -660455942, 0, -2835185893, 0, -814162351, 0], #[0, 1338237977, 0, -368299304, 0, -4329565916, 0, -2359797086, 0, 911867868, 0, -6538313825, 0, 2646566809, 0, 1300696523], #[-1068527812, 0, -660455942, 0, -473445987, 0, -554225349, 0, -1609354800, 0, -405492045, 0, -814162351, 0, -4414335714, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aBlock18 : Array (Array ℤ) :=
  #[#[40303457526, -23224986965, 23590258583, -40547659377, -30683280156, -226585414, -5477967772, 50330559999, 5108564423, 9120091358, -3210435952, -12974169539, -32894510117, 12771875126, -6736086534, -4750874812], #[-23224986965, 15926313715, -9989134009, 17408877025, 226585414, -10229809349, 5192080963, -13991331389, 18119603024, -1549957377, -17584355828, -19506891299, 18416342670, -2808076139, 8843864731, -4750874812], #[23590258583, -9989134009, 5587916697, -27382002426, -3210435952, 17584355828, -6736086534, 22741331389, 3641435577, 4915854336, 4032260672, -4383600875, -31427381271, 1264070568, -5477967772, 4750874812], #[-40547659377, 17408877025, -27382002426, 42327823622, 12974169539, -19506891299, 8843864731, -41580559999, -9369603024, -10664096929, 4383600875, 16171700558, 45905548718, -9405978167, 5192080963, 4750874812], #[-30683280156, 226585414, -3210435952, 12974169539, 40303457526, 23224986965, -5477967772, -50330559999, -32894510117, -12771875126, 23590258583, 40547659377, 5108564423, -9120091358, -6736086534, 4750874812], #[-226585414, -10229809349, 17584355828, -19506891299, 23224986965, 15926313715, -5192080963, -13991331389, -18416342670, -2808076139, 9989134009, 17408877025, -18119603024, -1549957377, -8843864731, -4750874812], #[-5477967772, 5192080963, -6736086534, 8843864731, -5477967772, -5192080963, -6168027011, 0, 8267972847, -281475243, -6736086534, -8843864731, 8267972847, 281475243, 4060189928, 0], #[50330559999, -13991331389, 22741331389, -41580559999, -50330559999, -13991331389, 0, 58071891388, 29035945694, 16535945694, -22741331389, -41580559999, -29035945694, 16535945694, 0, -10000000000], #[5108564423, 18119603024, 3641435577, -9369603024, -32894510117, -18416342670, 8267972847, 29035945694, 30474739956, 8267972847, -31427381271, -45905548718, -1438794262, 8267972847, 8267972847, -10000000000], #[9120091358, -1549957377, 4915854336, -10664096929, -12771875126, -2808076139, -281475243, 16535945694, 8267972847, -6168027011, -1264070568, -9405978167, -8267972847, 4060189928, 281475243, 0], #[-3210435952, -17584355828, 4032260672, 4383600875, 23590258583, 9989134009, -6736086534, -22741331389, -31427381271, -1264070568, 5587916697, 27382002426, 3641435577, -4915854336, -5477967772, -4750874812], #[-12974169539, -19506891299, -4383600875, 16171700558, 40547659377, 17408877025, -8843864731, -41580559999, -45905548718, -9405978167, 27382002426, 42327823622, 9369603024, -10664096929, -5192080963, 4750874812], #[-32894510117, 18416342670, -31427381271, 45905548718, 5108564423, -18119603024, 8267972847, -29035945694, -1438794262, -8267972847, 3641435577, 9369603024, 30474739956, -8267972847, 8267972847, 10000000000], #[12771875126, -2808076139, 1264070568, -9405978167, -9120091358, -1549957377, 281475243, 16535945694, 8267972847, 4060189928, -4915854336, -10664096929, -8267972847, -6168027011, -281475243, 0], #[-6736086534, 8843864731, -5477967772, 5192080963, -6736086534, -8843864731, 4060189928, 0, 8267972847, 281475243, -5477967772, -5192080963, 8267972847, -281475243, -6168027011, 0], #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 10000000000]]
private def aTable : Array (Array (Array ℤ)) := #[
aBlock0, aBlock1, aBlock2, aBlock3, aBlock4, aBlock5, aBlock6, aBlock7, aBlock8, aBlock9, aBlock10, aBlock11, aBlock12, aBlock13, aBlock14, aBlock15, aBlock16, aBlock17, aBlock18]

private def gTable : Array (Array (Array GaussianPair)) := #[
  #[#[(0, 0), (-22395176208886088939, -11104677490130936046), (-71847379558620115658, -62946818089442569068), (-26890586251579436122, -17784969489186913623), (-13205656383969025420, -26639446603728178134), (-37455695300089556211, -31417332616073746745), (-5982883117679812210, -22845616691318986919), (-18759594109341518705, -7293394157981034864)], #[(22395176208886088939, 11104677490130936046), (0, 0), (31062343524614031439, 12076482757311180521), (99868115184960677132, 6620228702345063122), (35443909643795842775, -20961563482925152859), (47104161831075896063, 10804376739581365050), (21491752756781691185, -19847088681101582148), (-95498054868811259739, -2114089236375400972)], #[(71847379558620115658, 62946818089442569068), (-31062343524614031439, -12076482757311180521), (0, 0), (-42032167243625707838, -23850231347785102670), (-11977179522277102884, -39398033519167243104), (-78113567490947504471, -62575861420399633727), (-2441778235409268302, -29152016820851850637), (-24014832615198645160, -6938702620149533586)], #[(26890586251579436122, 17784969489186913623), (-99868115184960677132, -6620228702345063122), (42032167243625707838, 23850231347785102670), (0, 0), (37814546787786786733, -45041114517884973858), (85174092813299033543, 33114161602595753550), (18970991611444447458, -29880466553051397652), (-48840836406596625860, -2133213122554926814)], #[(13205656383969025420, 26639446603728178134), (-35443909643795842775, 20961563482925152859), (11977179522277102884, 39398033519167243104), (-37814546787786786733, 45041114517884973858), (0, 0), (-2539662361430551616, 58755357720542574607), (31186985087859143189, -80217134720754168232), (-27731780274001072042, 10723704524037740158)], #[(37455695300089556211, 31417332616073746745), (-47104161831075896063, -10804376739581365050), (78113567490947504471, 62575861420399633727), (-85174092813299033543, -33114161602595753550), (2539662361430551616, -58755357720542574607), (0, 0), (6194217439580190469, -34847847486763473137), (-31842019276615031268, -5049215490808502074)], #[(5982883117679812210, 22845616691318986919), (-21491752756781691185, 19847088681101582148), (2441778235409268302, 29152016820851850637), (-18970991611444447458, 29880466553051397652), (-31186985087859143189, 80217134720754168232), (-6194217439580190469, 34847847486763473137), (0, 0), (-19843169344620245668, 12804910103831766911)], #[(18759594109341518705, 7293394157981034864), (95498054868811259739, 2114089236375400972), (24014832615198645160, 6938702620149533586), (48840836406596625860, 2133213122554926814), (27731780274001072042, -10723704524037740158), (31842019276615031268, 5049215490808502074), (19843169344620245668, -12804910103831766911), (0, 0)]],
  #[#[(0, 0), (83861778131986023629, -32641296560595443507), (26266861088804223222, 22272939342347517414), (24825605339488416477, -16776691108184242179), (40195740625754119369, -20778578842315448330), (12430274528980119507, 47264526985674618614), (29669805265751264055, 5016678155818476398), (-84556556304059414150, 11702897578664118805)], #[(-83861778131986023629, 32641296560595443507), (0, 0), (17883694263892022505, 34595644943616791376), (33651882800145114044, -28514538980155487789), (75124146890314911700, -49544067521929142730), (-8673497287597093022, 40106730364885008552), (37736795751345996829, 16115632850767434668), (-42723141615567655003, 10966372223377581998)], #[(-26266861088804223222, -22272939342347517414), (-17883694263892022505, -34595644943616791376), (0, 0), (3839291415801676165, -26126330459946550066), (-2982532067623717018, -34309420293441576625), (-58814353049385046226, 3504148673123524646), (36868624731802446505, -45957716358915747842), (-23535402174349429113, -11975397545359726992)], #[(-24825605339488416477, 16776691108184242179), (-33651882800145114044, 28514538980155487789), (-3839291415801676165, 26126330459946550066), (0, 0), (-58443199362122334636, 62218658568451516140), (-11312815368620899763, 19389973913416119075), (8342210061863322366, 39514104440257702638), (-20101736654112908609, 10391288067654778738)], #[(-40195740625754119369, 20778578842315448330), (-75124146890314911700, 49544067521929142730), (2982532067623717018, 34309420293441576625), (58443199362122334636, -62218658568451516140), (0, 0), (-13063855315097556386, 27107196249941883269), (31373142895718336761, 37472298313423648841), (-28042907456193599761, 10552885217551849500)], #[(-12430274528980119507, -47264526985674618614), (8673497287597093022, -40106730364885008552), (58814353049385046226, -3504148673123524646), (11312815368620899763, -19389973913416119075), (13063855315097556386, -27107196249941883269), (0, 0), (28629798895331187817, -14799740577615322736), (-27413865704130698022, -29655301138038130522)], #[(-29669805265751264055, -5016678155818476398), (-37736795751345996829, -16115632850767434668), (-36868624731802446505, 45957716358915747842), (-8342210061863322366, -39514104440257702638), (-31373142895718336761, -37472298313423648841), (-28629798895331187817, 14799740577615322736), (0, 0), (-22361118141910077728, -1982744403850962621)], #[(84556556304059414150, -11702897578664118805), (42723141615567655003, -10966372223377581998), (23535402174349429113, 11975397545359726992), (20101736654112908609, -10391288067654778738), (28042907456193599761, -10552885217551849500), (27413865704130698022, 29655301138038130522), (22361118141910077728, 1982744403850962621), (0, 0)]],
  #[#[(0, 0), (-5870406905882315870, 54092343376757799950), (-5870406905882478004, -54092343376757158137), (27295070234179766293, 29315832488815928952), (66536817252033963202, -442715), (33588063617335589457, -225632), (27295070234179434782, -29315832488816066108), (-67827841852046055127, -460062)], #[(5870406905882315870, -54092343376757799950), (0, 0), (-74883, -27364716560807388166), (52644960866573767393, 0), (27295070234179594818, -29315832488816077548), (23658136900096302658, -13612615962367026267), (11198416594464455028, -21543808139695213468), (-25691139725520261098, -36787723090419943490)], #[(5870406905882478004, 54092343376757158137), (74883, 27364716560807388166), (0, 0), (11198416594464522774, 21543808139695116966), (27295070234179606257, 29315832488815917512), (23658136900096394038, 13612615962366886976), (52644960866573767393, 0), (-25691139725520191768, 36787723090420132513)], #[(-27295070234179766293, -29315832488815928952), (-52644960866573767393, 0), (-11198416594464522774, -21543808139695116966), (0, 0), (-5870406905882541513, -54092343376757447289), (25691139725520002744, -36787723090420063183), (-74883, -27364716560807388166), (-23658136900096329628, -13612615962366924416)], #[(-66536817252033963202, 442715), (-27295070234179594818, 29315832488816077548), (-27295070234179606257, -29315832488815917512), (5870406905882541513, 54092343376757447289), (0, 0), (67827841852046055127, -460062), (5870406905882252361, -54092343376757510798), (-33588063617335589457, 0)], #[(-33588063617335589457, 225632), (-23658136900096302658, 13612615962367026267), (-23658136900096394038, -13612615962366886976), (-25691139725520002744, 36787723090420063183), (-67827841852046055127, 460062), (0, 0), (-25691139725520450122, -36787723090420012820), (-22463989811153544687, 50463)], #[(-27295070234179434782, 29315832488816066108), (-11198416594464455028, 21543808139695213468), (-52644960866573767393, 0), (74883, 27364716560807388166), (-5870406905882252361, 54092343376757510798), (25691139725520450122, 36787723090420012820), (0, 0), (-23658136900096367068, 13612615962366988826)], #[(67827841852046055127, 460062), (25691139725520261098, 36787723090419943490), (25691139725520191768, -36787723090420132513), (23658136900096329628, 13612615962366924416), (33588063617335589457, 0), (22463989811153544687, -50463), (23658136900096367068, -13612615962366988826), (0, 0)]],
  #[#[(0, 0), (1461392216128612903, -49655174773207326370), (62857642306448039034, 14384380169827813225), (11091685842896143667, -21264636704877041978), (12456861194885898516, -32158766586387826459), (22686398503588946582, -15881137986721345255), (34864238724478726398, -6706200657878428072), (-31724457822263545579, -41144444103569742232)], #[(-1461392216128612903, 49655174773207326370), (0, 0), (18936618895796812942, 30742811561863087591), (29519550020684552945, -26607738552454292347), (67917797661762345516, -47544431358288958161), (34480021404293318538, -698414737751439072), (28440729229715891604, 15552270762374251421), (-70061473295203391444, 27688939617437093857)], #[(-62857642306448039034, -14384380169827813225), (-18936618895796812942, -30742811561863087591), (0, 0), (2521865383469218076, -24475543582128674743), (-4879375161907639153, -32045903061289754068), (18233337444806063724, -30463645131944000991), (53509969379704318334, -37458533017035379536), (-25070788876009438314, -17449686359465305724)], #[(-11091685842896143667, 21264636704877041978), (-29519550020684552945, 26607738552454292347), (-2521865383469218076, 24475543582128674743), (0, 0), (-49995028725678629155, 56354099408572042599), (27802213588523286340, 43890129007403035467), (7815553136583847218, 29528852637350811111), (-21624245516834015616, 15137600040713983388)], #[(-12456861194885898516, 32158766586387826459), (-67917797661762345516, 47544431358288958161), (4879375161907639153, 32045903061289754068), (49995028725678629155, -56354099408572042599), (0, 0), (47156686129053747959, 15621107588549513756), (22405305784250785475, 28314629975457548116), (-35103840345692076969, 18630511997355597324)], #[(-22686398503588946582, 15881137986721345255), (-34480021404293318538, 698414737751439072), (-18233337444806063724, 30463645131944000991), (-27802213588523286340, -43890129007403035467), (-47156686129053747959, -15621107588549513756), (0, 0), (-7997012026458847332, 63984696512870781627), (-23776556055600631727, 3144145537787195171)], #[(-34864238724478726398, 6706200657878428072), (-28440729229715891604, -15552270762374251421), (-53509969379704318334, 37458533017035379536), (-7815553136583847218, -29528852637350811111), (-22405305784250785475, -28314629975457548116), (7997012026458847332, -63984696512870781627), (0, 0), (-23860578114354939419, -6007066730258833301)], #[(31724457822263545579, 41144444103569742232), (70061473295203391444, -27688939617437093857), (25070788876009438314, 17449686359465305724), (21624245516834015616, -15137600040713983388), (35103840345692076969, -18630511997355597324), (23776556055600631727, -3144145537787195171), (23860578114354939419, 6007066730258833301), (0, 0)]],
  #[#[(0, 0), (49117533039489352330, 11928228004914213983), (26666947470702444723, -12667843816062862100), (23153145423358308123, 9553699440805927908), (21282274401700634661, -35784245731003153535), (99156126363097418203, 15512498837893496318), (32112557253653566191, 10710159416724717273), (-93693072195588294879, -5528537716423344535)], #[(-49117533039489352330, -11928228004914213983), (0, 0), (22829892992448126073, -38557991844094207987), (41687328700205840206, 24897270922433046505), (-10084416168163816610, -36738354839830621092), (-95924726543424211680, -31992753027131744065), (88616630764125566814, 47113350205060043514), (-32466443802129034889, -5758545431299787175)], #[(-26666947470702444723, 12667843816062862100), (-22829892992448126073, 38557991844094207987), (0, 0), (6818243958920846677, 32153056037859425616), (-49126631992030909059, -16384682667449366352), (-30118358912603068656, 23329951183010193758), (-4458588223423648149, 41395270711761680673), (-21776151862392693141, 7344576454708569108)], #[(-23153145423358308123, -9553699440805927908), (-41687328700205840206, -24897270922433046505), (-6818243958920846677, -32153056037859425616), (0, 0), (-13007832902064110387, -18945708654601121554), (-29423300830101220801, -14882882345248445414), (-78254234547545381228, -51819217305044735898), (-18928161852462274138, -6312908352459908288)], #[(-21282274401700634661, 35784245731003153535), (10084416168163816610, 36738354839830621092), (49126631992030909059, 16384682667449366352), (13007832902064110387, 18945708654601121554), (0, 0), (-4885794870500622951, 44542695894829418584), (13724100524862902946, 26139040134190515958), (-24753670108986471630, 21623211588303862360)], #[(-99156126363097418203, -15512498837893496318), (95924726543424211680, 31992753027131744065), (30118358912603068656, -23329951183010193758), (29423300830101220801, 14882882345248445414), (4885794870500622951, -44542695894829418584), (0, 0), (46444288314661800224, 19943489117180530880), (-48286517028200862753, -5110748167276480661)], #[(-32112557253653566191, -10710159416724717273), (-88616630764125566814, -47113350205060043514), (4458588223423648149, -41395270711761680673), (78254234547545381228, 51819217305044735898), (-13724100524862902946, -26139040134190515958), (-46444288314661800224, -19943489117180530880), (0, 0), (-24252642363800831569, -6257048375552660678)], #[(93693072195588294879, 5528537716423344535), (32466443802129034889, 5758545431299787175), (21776151862392693141, -7344576454708569108), (18928161852462274138, 6312908352459908288), (24753670108986471630, -21623211588303862360), (48286517028200862753, 5110748167276480661), (24252642363800831569, 6257048375552660678), (0, 0)]],
  #[#[(0, 0), (24282698396301173540, -12213159901528199689), (38508503298046143025, -26026542562811670203), (14055214155361720923, -20705693430377351893), (50299273901090396147, 9390064760097907261), (2387172277906763236, -27076043372354433043), (9973855368848281212, -45396122666046773808), (-27293879811396195753, -43280877948775179942)], #[(-24282698396301173540, 12213159901528199689), (0, 0), (-61058255984536573979, 18198206635186894680), (-27293879811396195753, -43280877948775179942), (-23098960341928032766, 34028652008688838030), (-23098960341927963104, -15679785633051786311), (-34528243411560499066, -5479354963577066715), (-23098960341927903575, 0)], #[(-38508503298046143025, 26026542562811670203), (61058255984536573979, -18198206635186894680), (0, 0), (9973855368848281212, -45396122666046773808), (5625412640893603447, 63463691046376072163), (-17837795203719305613, -30067191191979042899), (-51826670995859291136, -35180418480338984028), (-34528243411560499066, -5479354963577066715)], #[(-14055214155361720923, 20705693430377351893), (27293879811396195753, 43280877948775179942), (-9973855368848281212, 45396122666046773808), (0, 0), (-2387172277906763236, 27076043372354433043), (-50299273901090396147, -9390064760097907261), (-38508503298046143025, 26026542562811670203), (-24282698396301173540, 12213159901528199689)], #[(-50299273901090396147, -9390064760097907261), (23098960341928032766, -34028652008688838030), (-5625412640893603447, -63463691046376072163), (2387172277906763236, -27076043372354433043), (0, 0), (-8526514950738948250, -21467661998289124549), (-17837795203719305613, -30067191191979042899), (-23098960341927963104, -15679785633051786311)], #[(-2387172277906763236, 27076043372354433043), (23098960341927963104, 15679785633051786311), (17837795203719305613, 30067191191979042899), (50299273901090396147, 9390064760097907261), (8526514950738948250, 21467661998289124549), (0, 0), (5625412640893603447, 63463691046376072163), (-23098960341928032766, 34028652008688838030)], #[(-9973855368848281212, 45396122666046773808), (34528243411560499066, 5479354963577066715), (51826670995859291136, 35180418480338984028), (38508503298046143025, -26026542562811670203), (17837795203719305613, 30067191191979042899), (-5625412640893603447, -63463691046376072163), (0, 0), (-61058255984536573979, 18198206635186894680)], #[(27293879811396195753, 43280877948775179942), (23098960341927903575, 0), (34528243411560499066, 5479354963577066715), (24282698396301173540, -12213159901528199689), (23098960341927963104, 15679785633051786311), (23098960341928032766, -34028652008688838030), (61058255984536573979, -18198206635186894680), (0, 0)]],
  #[#[(0, 0), (550224773046799671, 48411749400841441750), (-20782159051418973440, 26349372796975850476), (-29027184399197911154, -33353783318269391979), (-40509549659653099249, 5946912172239645942), (80924498266028369740, -19607815463165110058), (-81137528476707906547, 11022019585211540941), (-27290045078664650261, 3164983670202972007)], #[(-550224773046799671, -48411749400841441750), (0, 0), (-52380593989182000199, 7689613797253955107), (-9141740140529667807, -22859662869556524877), (-27478412888026363732, -19264589452870064989), (16765354181870762824, -34420662335820762689), (-24021606179753611129, -37016365639899097400), (-22811894921854298635, -10317892290314983881)], #[(20782159051418973440, -26349372796975850476), (52380593989182000199, -7689613797253955107), (0, 0), (2185896318392329619, -24522590739805439856), (-13387080851166839900, -46527263981831773143), (18883917475574391745, -16438951061912668217), (12369141254983519960, -42358626432595002221), (-25950869050113515059, -28149804475768918816)], #[(29027184399197911154, 33353783318269391979), (9141740140529667807, 22859662869556524877), (-2185896318392329619, 24522590739805439856), (0, 0), (-18216188233785161281, 40289239034988231088), (29276315088368880210, 15711876136805833473), (7683069404605231281, 52336014484503954812), (-23525293172779427077, 23463295975343354586)], #[(40509549659653099249, -5946912172239645942), (27478412888026363732, 19264589452870064989), (13387080851166839900, 46527263981831773143), (18216188233785161281, -40289239034988231088), (0, 0), (27048254683290596710, -4812026664104136753), (80881964968974489710, -12762883130502348482), (-83145578963867004363, 4478118534530509718)], #[(-80924498266028369740, 19607815463165110058), (-16765354181870762824, 34420662335820762689), (-18883917475574391745, 16438951061912668217), (-29276315088368880210, -15711876136805833473), (-27048254683290596710, 4812026664104136753), (0, 0), (-40626262427243646787, 7642168856173153479), (-20466724818308916269, 3004570921436495144)], #[(81137528476707906547, -11022019585211540941), (24021606179753611129, 37016365639899097400), (-12369141254983519960, 42358626432595002221), (-7683069404605231281, -52336014484503954812), (-80881964968974489710, 12762883130502348482), (40626262427243646787, -7642168856173153479), (0, 0), (-41108574138375122814, 4356727664570410960)], #[(27290045078664650261, -3164983670202972007), (22811894921854298635, 10317892290314983881), (25950869050113515059, 28149804475768918816), (23525293172779427077, -23463295975343354586), (83145578963867004363, -4478118534530509718), (20466724818308916269, -3004570921436495144), (41108574138375122814, -4356727664570410960), (0, 0)]],
  #[#[(0, 0), (-37498082936655284295, -22503212821151156648), (16324051408734726477, -29793986087448489966), (-9351088717148629169, -27625810391394415788), (42029919419923743946, 77026619981959172297), (-53309989347400406587, -59513219214917357581), (12053698861928416380, -51674361537087191642), (-27762441152967935234, -11244291635638024520)], #[(37498082936655284295, 22503212821151156648), (0, 0), (25253890329370930796, -10511537246972870987), (17120417899320796299, -41164020875262761257), (22740774744099768907, 19751197708195978810), (84842387515727831904, 18420319077322961406), (38904023652373073390, -10727515034542878192), (-87805185192760487624, -5936110175004092001)], #[(-16324051408734726477, 29793986087448489966), (-25253890329370930796, 10511537246972870987), (0, 0), (-37170965272540321743, -9852025116842346442), (-6393590703038081603, 26368281498622688654), (-28913704173590494736, 21198157249813434230), (-64486681412274362071, 48785229809201719250), (-20408148758332655520, 6011738552008121576)], #[(9351088717148629169, 27625810391394415788), (-17120417899320796299, 41164020875262761257), (37170965272540321743, 9852025116842346442), (0, 0), (7927494878946201163, 20469854017537121259), (4865161067956939156, 42633178800299355700), (35293371411413722016, 32634573225730666524), (-25070041117717062319, 25061763212208139599)], #[(-42029919419923743946, -77026619981959172297), (-22740774744099768907, -19751197708195978810), (6393590703038081603, -26368281498622688654), (-7927494878946201163, -20469854017537121259), (0, 0), (-24475545479315445325, -34253620513694404572), (-1461858107742518919, -35203603953852857248), (-19858975699149197027, -12294666350901918303)], #[(53309989347400406587, 59513219214917357581), (-84842387515727831904, -18420319077322961406), (28913704173590494736, -21198157249813434230), (-4865161067956939156, -42633178800299355700), (24475545479315445325, 34253620513694404572), (0, 0), (52388428289490809118, -37453068221025306601), (-43385527746851063193, -6164678332048485954)], #[(-12053698861928416380, 51674361537087191642), (-38904023652373073390, 10727515034542878192), (64486681412274362071, -48785229809201719250), (-35293371411413722016, -32634573225730666524), (1461858107742518919, 35203603953852857248), (-52388428289490809118, 37453068221025306601), (0, 0), (-27634403780036476933, 4566244729376713754)], #[(27762441152967935234, 11244291635638024520), (87805185192760487624, 5936110175004092001), (20408148758332655520, -6011738552008121576), (25070041117717062319, -25061763212208139599), (19858975699149197027, 12294666350901918303), (43385527746851063193, 6164678332048485954), (27634403780036476933, -4566244729376713754), (0, 0)]],
  #[#[(0, 0), (0, -21688029530921313348), (12462655832459400900, -25561514032257345998), (-19165490661034206877, -31839610326833128530), (34417623567456992127, -32385278436257858186), (-3865553841984569459, -29208377730143936230), (-25430631989507400453, -71162753025963664441), (-21480701302344282844, -18696358343511240697)], #[(0, 21688029530921313348), (0, 0), (34417623567456992127, 32385278436257858186), (-19165490661034206877, 31839610326833128530), (12462655832459400900, 25561514032257345998), (-25430631989507400453, 71162753025963664441), (-3865553841984569459, 29208377730143936230), (-21480701302344282844, 18696358343511240697)], #[(-12462655832459400900, 25561514032257345998), (-34417623567456992127, -32385278436257858186), (0, 0), (-31460500563850676291, 9188173742630591587), (0, 58454795400139744612), (-49818104426641743967, -5115362641417207859), (-26096336410400828115, 25154687959125895800), (-22912483793342318674, 4677651633554072250)], #[(19165490661034206877, 31839610326833128530), (19165490661034206877, -31839610326833128530), (31460500563850676291, -9188173742630591587), (0, 0), (31460500563850676291, 9188173742630591587), (46879083094717293160, -52694360748936389247), (46879083094717293160, 52694360748936389247), (-79300164187997730842, 0)], #[(-34417623567456992127, 32385278436257858186), (-12462655832459400900, -25561514032257345998), (0, -58454795400139744612), (-31460500563850676291, -9188173742630591587), (0, 0), (-26096336410400828115, -25154687959125895800), (-49818104426641743967, 5115362641417207859), (-22912483793342318674, -4677651633554072250)], #[(3865553841984569459, 29208377730143936230), (25430631989507400453, -71162753025963664441), (49818104426641743967, 5115362641417207859), (-46879083094717293160, 52694360748936389247), (26096336410400828115, 25154687959125895800), (0, 0), (0, 47199966142874799675), (-36863296885711396729, 17722277179789042986)], #[(25430631989507400453, 71162753025963664441), (3865553841984569459, -29208377730143936230), (26096336410400828115, -25154687959125895800), (-46879083094717293160, -52694360748936389247), (49818104426641743967, -5115362641417207859), (0, -47199966142874799675), (0, 0), (-36863296885711396729, -17722277179789042986)], #[(21480701302344282844, 18696358343511240697), (21480701302344282844, -18696358343511240697), (22912483793342318674, -4677651633554072250), (79300164187997730842, 0), (22912483793342318674, 4677651633554072250), (36863296885711396729, -17722277179789042986), (36863296885711396729, 17722277179789042986), (0, 0)]],
  #[#[(0, 0), (5677234371655157833, -68256571422307229083), (5677234371655157833, 68256571422307229083), (-38918453785257193744, -14875883527302357051), (-22367689801101969114, -29782683848152101057), (-22367689801101969114, 29782683848152101057), (-38918453785257193744, 14875883527302357051), (-27525169778695432520, 0)], #[(-5677234371655157833, 68256571422307229083), (0, 0), (0, 34364387447873496019), (-39772290427992822802, 10066312226947316653), (-49765901682168466967, -19862031463406288830), (-10848714284568788048, 22543303019404271135), (-21621792723198066477, 21154991148439540700), (-23158960050221166248, 8975931526730408000)], #[(-5677234371655157833, -68256571422307229083), (0, -34364387447873496019), (0, 0), (-21621792723198066477, -21154991148439540700), (-10848714284568788048, -22543303019404271135), (-49765901682168466967, 19862031463406288830), (-39772290427992822802, -10066312226947316653), (-23158960050221166248, -8975931526730408000)], #[(38918453785257193744, 14875883527302357051), (39772290427992822802, -10066312226947316653), (21621792723198066477, 21154991148439540700), (0, 0), (30562911707784357256, -62609794456714567072), (6684915874049414525, 31890859614337707019), (0, 58347390007693427359), (-52110698511539948317, 32100618370989780599)], #[(22367689801101969114, 29782683848152101057), (49765901682168466967, 19862031463406288830), (10848714284568788048, 22543303019404271135), (-30562911707784357256, 62609794456714567072), (0, 0), (0, 23290745241607548679), (-6684915874049414525, 31890859614337707019), (-23248184674580629675, 24698126940386885857)], #[(22367689801101969114, -29782683848152101057), (10848714284568788048, -22543303019404271135), (49765901682168466967, -19862031463406288830), (-6684915874049414525, -31890859614337707019), (0, -23290745241607548679), (0, 0), (-30562911707784357256, -62609794456714567072), (-23248184674580629675, -24698126940386885857)], #[(38918453785257193744, -14875883527302357051), (21621792723198066477, -21154991148439540700), (39772290427992822802, 10066312226947316653), (0, -58347390007693427359), (6684915874049414525, -31890859614337707019), (30562911707784357256, 62609794456714567072), (0, 0), (-52110698511539948317, -32100618370989780599)], #[(27525169778695432520, 0), (23158960050221166248, -8975931526730408000), (23158960050221166248, 8975931526730408000), (52110698511539948317, -32100618370989780599), (23248184674580629675, -24698126940386885857), (23248184674580629675, 24698126940386885857), (52110698511539948317, 32100618370989780599), (0, 0)]],
  #[#[(0, 0), (-46175767393154745325, -52789839408292799612), (-14912464931370486486, -27661539941595162661), (-42618003778494331583, 3711039841800343378), (9349201098531083267, -41745161415311357422), (-25431139949850342058, -18460756298725860682), (-6611716767967931261, -22862547709004222087), (-21779404693695878619, -9595228895369745043)], #[(46175767393154745325, 52789839408292799612), (0, 0), (-17250732794749818293, -52171004176404649308), (-39042634770011279797, 35838730086916318611), (40715396342948398123, -33926367395640650628), (-49411481155233880572, -24039696104074225810), (-2587761744009729604, -33547688618460804714), (-32904985717977413741, -7028928608589992355)], #[(14912464931370486486, 27661539941595162661), (17250732794749818293, 52171004176404649308), (0, 0), (-8446163251552308178, 30988783019693145602), (46409915760443749423, 11941048474943193410), (-53188940876408559377, 46524865188574872714), (20854721435804050190, -75162966315014044171), (-34966208147907758390, 16576524431866829654)], #[(42618003778494331583, -3711039841800343378), (39042634770011279797, -35838730086916318611), (8446163251552308178, -30988783019693145602), (0, 0), (19950970984552659307, -17451301344659434375), (-5659099665086258596, -47586169320014141437), (6011871150478314933, -21942357336299484703), (-25712980962374839546, -32163827076908681805)], #[(-9349201098531083267, 41745161415311357422), (-40715396342948398123, 33926367395640650628), (-46409915760443749423, -11941048474943193410), (-19950970984552659307, 17451301344659434375), (0, 0), (-31837118298597376055, 4247380975920289105), (-28456165456679571538, -29764337884569630346), (-22547214844325935054, 3038542902052822531)], #[(25431139949850342058, 18460756298725860682), (49411481155233880572, 24039696104074225810), (53188940876408559377, -46524865188574872714), (5659099665086258596, 47586169320014141437), (31837118298597376055, -4247380975920289105), (0, 0), (21082046751383578125, -32449409536316185610), (-77269649605419931077, 10667340872611740106)], #[(6611716767967931261, 22862547709004222087), (2587761744009729604, 33547688618460804714), (-20854721435804050190, 75162966315014044171), (-6011871150478314933, 21942357336299484703), (28456165456679571538, 29764337884569630346), (-21082046751383578125, 32449409536316185610), (0, 0), (-21156257061013418307, 18505576374337053519)], #[(21779404693695878619, 9595228895369745043), (32904985717977413741, 7028928608589992355), (34966208147907758390, -16576524431866829654), (25712980962374839546, 32163827076908681805), (22547214844325935054, -3038542902052822531), (77269649605419931077, -10667340872611740106), (21156257061013418307, -18505576374337053519), (0, 0)]],
  #[#[(0, 0), (-23847910539241169151, 23506114911722187516), (16403828832964707558, 21027820428433079292), (15174719924342338651, 29849424626758032283), (-7071690572369270532, 43503467488630569052), (-20211308034174038396, 35069647807086731705), (8062726546789000341, 39665723369139113872), (-22219582985761444896, 14749405557190825741)], #[(23847910539241169151, -23506114911722187516), (0, 0), (21738877577683024042, 4217324217385146526), (27993879678469377167, 4550535082243924148), (56355193159971373937, 4574338261045635792), (111676305215508330802, 5514631773300349782), (37604713898375006286, 4661260523222038157), (-100237651011940061788, -2280500072507513331)], #[(-16403828832964707558, -21027820428433079292), (-21738877577683024042, -4217324217385146526), (0, 0), (-95798988333543481385, -29586165605595255825), (-34930214382117488889, -9378194004805159342), (-26823998558258888119, -6182722033467239663), (-50704492147246399959, -14963741762585410972), (-17941047341663446002, -2916400523191164320)], #[(-15174719924342338651, -29849424626758032283), (-27993879678469377167, -4550535082243924148), (95798988333543481385, 29586165605595255825), (0, 0), (-54902478980424803014, -13511112775348478886), (-37144947062410141554, -7489643834972741062), (-107673072703668539517, -30141627771791943307), (-21955390975195865183, -2885381953627958098)], #[(7071690572369270532, -43503467488630569052), (-56355193159971373937, -4574338261045635792), (34930214382117488889, 9378194004805159342), (54902478980424803014, 13511112775348478886), (0, 0), (-113527448232395848888, -12922267557393795609), (111775197660974858615, 23701723330468533262), (-36102191209462640410, -2168453238566092521)], #[(20211308034174038396, -35069647807086731705), (-111676305215508330802, -5514631773300349782), (26823998558258888119, 6182722033467239663), (37144947062410141554, 7489643834972741062), (113527448232395848888, 12922267557393795609), (0, 0), (56454595452682922669, 9176956538786271411), (-52833455583019631344, -1866832237933848019)], #[(-8062726546789000341, -39665723369139113872), (-37604713898375006286, -4661260523222038157), (50704492147246399959, 14963741762585410972), (107673072703668539517, 30141627771791943307), (-111775197660974858615, -23701723330468533262), (-56454595452682922669, -9176956538786271411), (0, 0), (-27401211316383359008, -2631837531364466846)], #[(22219582985761444896, -14749405557190825741), (100237651011940061788, 2280500072507513331), (17941047341663446002, 2916400523191164320), (21955390975195865183, 2885381953627958098), (36102191209462640410, 2168453238566092521), (52833455583019631344, 1866832237933848019), (27401211316383359008, 2631837531364466846), (0, 0)]],
  #[#[(0, 0), (30127865817339589754, -7486073820878172907), (35402645311652923015, 53586895831140211094), (-807561761107740341, -51441987413970076805), (51332978290764098926, 3443191092142039799), (23860365671485042176, -22667182394384029766), (9020456236830446773, -29704561421416102373), (-51701875008694662371, -38102740327508155345)], #[(-30127865817339589754, 7486073820878172907), (0, 0), (-23992121774371158137, 21960753852864653981), (-27871651461574960930, -10301067379040993059), (-53197941830703602458, 40648728739267072010), (-35726356061983182781, -50924386231320244960), (-21659053920730332247, -22799170080136512140), (-22807551520748327591, -765235176007543951)], #[(-35402645311652923015, -53586895831140211094), (23992121774371158137, -21960753852864653981), (0, 0), (-7862381793059090567, -28684729171920641274), (42640210809707710852, -46109198938732197161), (10100430322975033583, -25478007977586709511), (404785805266868836, -22816795123286727930), (-22464266214637915873, -23646768138048232547)], #[(807561761107740341, 51441987413970076805), (27871651461574960930, 10301067379040993059), (7862381793059090567, 28684729171920641274), (0, 0), (24081647218500934120, 25349286850380345730), (44574719175851422007, -2979957374096404011), (43321992052488671009, -51044541018071022953), (-48234141809520187893, 40220807656821283626)], #[(-51332978290764098926, -3443191092142039799), (53197941830703602458, -40648728739267072010), (-42640210809707710852, 46109198938732197161), (-24081647218500934120, -25349286850380345730), (0, 0), (5260745164325838780, -44363389138719769429), (-8858948616856463929, -28363003609402039363), (-28244033785065174832, -9322300717868069361)], #[(-23860365671485042176, 22667182394384029766), (35726356061983182781, 50924386231320244960), (-10100430322975033583, 25478007977586709511), (-44574719175851422007, 2979957374096404011), (-5260745164325838780, 44363389138719769429), (0, 0), (-49026273105083697040, -38289557008798095235), (-25962222633288904096, 8781262958981938708)], #[(-9020456236830446773, 29704561421416102373), (21659053920730332247, 22799170080136512140), (-404785805266868836, 22816795123286727930), (-43321992052488671009, 51044541018071022953), (8858948616856463929, 28363003609402039363), (49026273105083697040, 38289557008798095235), (0, 0), (-23161618923342596957, 22834973743628942115)], #[(51701875008694662371, 38102740327508155345), (22807551520748327591, 765235176007543951), (22464266214637915873, 23646768138048232547), (48234141809520187893, -40220807656821283626), (28244033785065174832, 9322300717868069361), (25962222633288904096, -8781262958981938708), (23161618923342596957, -22834973743628942115), (0, 0)]],
  #[#[(0, 0), (0, 79610585020404431456), (34147322965912530025, -16202831938679408925), (0, -44084004388181684884), (0, -28372731549255690337), (-44084004388181684884, -44084004388181684884), (44084004388181684884, -44084004388181684884), (-34147322965912530025, -16202831938679408925)], #[(0, -79610585020404431456), (0, 0), (20917766086634291744, -20917766086634291744), (0, -28372731549255690337), (0, -20917766086634291744), (-16202831938679408925, -34147322965912530025), (16202831938679408925, -34147322965912530025), (-20917766086634291744, -20917766086634291744)], #[(-34147322965912530025, 16202831938679408925), (-20917766086634291744, 20917766086634291744), (0, 0), (-34147322965912530025, -16202831938679408925), (-20917766086634291744, -20917766086634291744), (-28372731549255690337, 0), (-79610585020404431456, 0), (-20917766086634291744, 0)], #[(0, 44084004388181684884), (0, 28372731549255690337), (34147322965912530025, 16202831938679408925), (0, 0), (0, -79610585020404431456), (-44084004388181684884, 44084004388181684884), (44084004388181684884, 44084004388181684884), (-34147322965912530025, 16202831938679408925)], #[(0, 28372731549255690337), (0, 20917766086634291744), (20917766086634291744, 20917766086634291744), (0, 79610585020404431456), (0, 0), (-16202831938679408925, 34147322965912530025), (16202831938679408925, 34147322965912530025), (-20917766086634291744, 20917766086634291744)], #[(44084004388181684884, 44084004388181684884), (16202831938679408925, 34147322965912530025), (28372731549255690337, 0), (44084004388181684884, -44084004388181684884), (16202831938679408925, -34147322965912530025), (0, 0), (44084004388181684884, 0), (-79610585020404431456, 0)], #[(-44084004388181684884, 44084004388181684884), (-16202831938679408925, 34147322965912530025), (79610585020404431456, 0), (-44084004388181684884, -44084004388181684884), (-16202831938679408925, -34147322965912530025), (-44084004388181684884, 0), (0, 0), (-28372731549255690337, 0)], #[(34147322965912530025, 16202831938679408925), (20917766086634291744, 20917766086634291744), (20917766086634291744, 0), (34147322965912530025, -16202831938679408925), (20917766086634291744, -20917766086634291744), (79610585020404431456, 0), (28372731549255690337, 0), (0, 0)]],
  #[#[(0, 0), (64522571492165185083, -26726124191242779828), (-11070323109680288352, -26726124191242386889), (0, -26726124191242448365), (11070323109680288352, -26726124191242386889), (26726124191242448365, -26726124191242448365), (-64522571492165185083, -26726124191242090053), (-26726124191242448365, -26726124191242448365)], #[(-64522571492165185083, 26726124191242779828), (0, 0), (-18898223650461365579, -18898223650461365579), (-11070323109680288352, -26726124191242505236), (142857, -37796447300922731157), (26726124191242779828, -64522571492165185083), (-37796447300922731157, 142857), (-26726124191242505236, -11070323109680288352)], #[(11070323109680288352, 26726124191242386889), (18898223650461365579, 18898223650461365579), (0, 0), (64522571492165185083, -26726124191242090053), (37796447300922588300, 0), (26726124191242386889, 11070323109680288352), (0, 37796447300922588300), (-26726124191242090053, 64522571492165185083)], #[(0, 26726124191242448365), (11070323109680288352, 26726124191242505236), (-64522571492165185083, 26726124191242090053), (0, 0), (64522571492165185083, 26726124191242090053), (26726124191242448365, 26726124191242448365), (-11070323109680288352, 26726124191242386889), (-26726124191242448365, 26726124191242448365)], #[(-11070323109680288352, 26726124191242386889), (-142857, 37796447300922731157), (-37796447300922588300, 0), (-64522571492165185083, -26726124191242090053), (0, 0), (26726124191242090053, 64522571492165185083), (-18898223650461294150, 18898223650461294150), (-26726124191242386889, 11070323109680288352)], #[(-26726124191242448365, 26726124191242448365), (-26726124191242779828, 64522571492165185083), (-26726124191242386889, -11070323109680288352), (-26726124191242448365, -26726124191242448365), (-26726124191242090053, -64522571492165185083), (0, 0), (-26726124191242386889, 11070323109680288352), (-26726124191242448365, 0)], #[(64522571492165185083, 26726124191242090053), (37796447300922731157, -142857), (0, -37796447300922588300), (11070323109680288352, -26726124191242386889), (18898223650461294150, -18898223650461294150), (26726124191242386889, -11070323109680288352), (0, 0), (-26726124191242090053, -64522571492165185083)], #[(26726124191242448365, 26726124191242448365), (26726124191242505236, 11070323109680288352), (26726124191242090053, -64522571492165185083), (26726124191242448365, -26726124191242448365), (26726124191242386889, -11070323109680288352), (26726124191242448365, 0), (26726124191242090053, 64522571492165185083), (0, 0)]],
  #[#[(0, 0), (31827102261887830409, 0), (95635512325358135284, 0), (48362397598779691309, 0), (10999097443978041824, -44528962415046570100), (10999097443978041824, 44528962415046570100), (-97839177688910621991, 0), (-47702195174892063917, 0)], #[(-31827102261887830409, 0), (0, 0), (-47702195174892063917, 0), (-93087842862549660116, 0), (-23096766690957180318, -18664907556312379416), (-23096766690957180318, 18664907556312379416), (-24015013885688310467, 0), (-19090105066685650241, 0)], #[(-95635512325358135284, 0), (47702195174892063917, 0), (0, 0), (97839177688910621991, 0), (-10999097443978041824, -44528962415046570100), (-10999097443978041824, 44528962415046570100), (-48362397598779691309, 0), (-31827102261887830409, 0)], #[(-48362397598779691309, 0), (93087842862549660116, 0), (-97839177688910621991, 0), (0, 0), (-22498579027770332339, -30824070686648188161), (-22498579027770332339, 30824070686648188161), (-32364474888986693147, 0), (-24015013885688310467, 0)], #[(-10999097443978041824, 44528962415046570100), (23096766690957180318, 18664907556312379416), (10999097443978041824, 44528962415046570100), (22498579027770332339, 30824070686648188161), (0, 0), (0, 23622924544406927180), (-22498579027770332339, 30824070686648188161), (-23096766690957180318, 18664907556312379416)], #[(-10999097443978041824, -44528962415046570100), (23096766690957180318, -18664907556312379416), (10999097443978041824, -44528962415046570100), (22498579027770332339, -30824070686648188161), (0, -23622924544406927180), (0, 0), (-22498579027770332339, -30824070686648188161), (-23096766690957180318, -18664907556312379416)], #[(97839177688910621991, 0), (24015013885688310467, 0), (48362397598779691309, 0), (32364474888986693147, 0), (22498579027770332339, -30824070686648188161), (22498579027770332339, 30824070686648188161), (0, 0), (-93087842862549660116, 0)], #[(47702195174892063917, 0), (19090105066685650241, 0), (31827102261887830409, 0), (24015013885688310467, 0), (23096766690957180318, -18664907556312379416), (23096766690957180318, 18664907556312379416), (93087842862549660116, 0), (0, 0)]],
  #[#[(0, 0), (0, 31976200192248307320), (11126046697815720859, 23103474027277298639), (20048443395120922904, 15988100096124133588), (56174490092936518359, -12821460790906936136), (31174490092936683551, 39091574123401416675), (31174490092936648333, 7115373931153123396), (-24999999999999929234, 51913034914308482545)], #[(0, -31976200192248307320), (0, 0), (56174490092936518359, 12821460790906936136), (31174490092936648333, -7115373931153123396), (11126046697815720859, -23103474027277298639), (31174490092936683551, -39091574123401416675), (20048443395120922904, -15988100096124133588), (-24999999999999929234, -51913034914308482545)], #[(-11126046697815720859, -23103474027277298639), (-56174490092936518359, -12821460790906936136), (0, 0), (45048443395120983700, -35924934818184231419), (0, -25642921581813810849), (-11126046697815716831, -48746395609091104676), (13873953302184231010, -28809560887031035145), (-24999999999999969518, -19936834722060093497)], #[(-20048443395120922904, -15988100096124133588), (-31174490092936648333, 7115373931153123396), (-45048443395120983700, 35924934818184231419), (0, 0), (-13873953302184231010, -28809560887031035145), (-45048443395120855599, -21694186955877930460), (0, -57619121774061913033), (-24999999999999978922, -5706086859753765736)], #[(-56174490092936518359, 12821460790906936136), (-11126046697815720859, 23103474027277298639), (0, 25642921581813810849), (13873953302184231010, 28809560887031035145), (0, 0), (-11126046697815716831, 48746395609091104676), (45048443395120983700, 35924934818184231419), (-24999999999999969518, 19936834722060093497)], #[(-31174490092936683551, -39091574123401416675), (-31174490092936683551, 39091574123401416675), (11126046697815716831, 48746395609091104676), (45048443395120855599, 21694186955877930460), (11126046697815716831, -48746395609091104676), (0, 0), (45048443395120855599, -21694186955877930460), (-50000000000000000000, 0)], #[(-31174490092936648333, -7115373931153123396), (-20048443395120922904, 15988100096124133588), (-13873953302184231010, 28809560887031035145), (0, 57619121774061913033), (-45048443395120983700, -35924934818184231419), (-45048443395120855599, 21694186955877930460), (0, 0), (-24999999999999978922, 5706086859753765736)], #[(24999999999999929234, -51913034914308482545), (24999999999999929234, 51913034914308482545), (24999999999999969518, 19936834722060093497), (24999999999999978922, 5706086859753765736), (24999999999999969518, -19936834722060093497), (50000000000000000000, 0), (24999999999999978922, -5706086859753765736), (0, 0)]],
  #[#[(0, 0), (65003415492325426952, 0), (31858797028746353564, 0), (43207977594589227919, 0), (-121291064162957494017, 0), (24462850042891073200, 0), (128864863066407844712, 0), (-56387467817325093608, 0)], #[(-65003415492325426952, 0), (0, 0), (62481655132669630096, 0), (128864863066407844712, 0), (-42321884437370903007, 0), (39224139768052650838, 0), (-131169219528730498927, 0), (-30194837529436739153, 0)], #[(-31858797028746353564, 0), (-62481655132669630096, 0), (0, 0), (-121291064162957494017, 0), (-25231412973540698083, 0), (105376225079985415088, 0), (-42321884437370903007, 0), (-20357087014285128902, 0)], #[(-43207977594589227919, 0), (-128864863066407844712, 0), (121291064162957494017, 0), (0, 0), (-31858797028746353564, 0), (56387467817325093608, 0), (-65003415492325426952, 0), (-24462850042891073200, 0)], #[(121291064162957494017, 0), (42321884437370903007, 0), (25231412973540698083, 0), (31858797028746353564, 0), (0, 0), (20357087014285128902, 0), (62481655132669630096, 0), (-105376225079985415088, 0)], #[(-24462850042891073200, 0), (-39224139768052650838, 0), (-105376225079985415088, 0), (-56387467817325093608, 0), (-20357087014285128902, 0), (0, 0), (-30194837529436739153, 0), (-17061134773748706754, 0)], #[(-128864863066407844712, 0), (131169219528730498927, 0), (42321884437370903007, 0), (65003415492325426952, 0), (-62481655132669630096, 0), (30194837529436739153, 0), (0, 0), (-39224139768052650838, 0)], #[(56387467817325093608, 0), (30194837529436739153, 0), (20357087014285128902, 0), (24462850042891073200, 0), (105376225079985415088, 0), (17061134773748706754, 0), (39224139768052650838, 0), (0, 0)]],
  #[#[(0, 0), (-23961466227128936088, 23961466227128936088), (0, 47922932454257872176), (47685581033876716038, 43159234680790324683), (-43159234680790324683, -47685581033876716038), (-47922932454257872176, 0), (-9007856771433315625, 27968273804713070235), (-27968273804713070235, 9007856771433315625)], #[(23961466227128936088, -23961466227128936088), (0, 0), (47922932454257872176, 0), (27968273804713070235, -9007856771433315625), (9007856771433315625, -27968273804713070235), (0, -47922932454257872176), (43159234680790324683, 47685581033876716038), (-47685581033876716038, -43159234680790324683)], #[(0, -47922932454257872176), (-47922932454257872176, 0), (0, 0), (47685581033876716038, -43159234680790324683), (-9007856771433315625, -27968273804713070235), (-23961466227128936088, -23961466227128936088), (-43159234680790324683, 47685581033876716038), (-27968273804713070235, -9007856771433315625)], #[(-47685581033876716038, -43159234680790324683), (-27968273804713070235, 9007856771433315625), (-47685581033876716038, 43159234680790324683), (0, 0), (-22767585272904521359, -22767585272904521359), (-27968273804713070235, -9007856771433315625), (-22767585272904521359, 22767585272904521359), (-22767585272904521359, 0)], #[(43159234680790324683, 47685581033876716038), (-9007856771433315625, 27968273804713070235), (9007856771433315625, 27968273804713070235), (22767585272904521359, 22767585272904521359), (0, 0), (-43159234680790324683, 47685581033876716038), (0, 22767585272904521359), (-22767585272904521359, 22767585272904521359)], #[(47922932454257872176, 0), (0, 47922932454257872176), (23961466227128936088, 23961466227128936088), (27968273804713070235, 9007856771433315625), (43159234680790324683, -47685581033876716038), (0, 0), (9007856771433315625, 27968273804713070235), (-47685581033876716038, 43159234680790324683)], #[(9007856771433315625, -27968273804713070235), (-43159234680790324683, -47685581033876716038), (43159234680790324683, -47685581033876716038), (22767585272904521359, -22767585272904521359), (0, -22767585272904521359), (-9007856771433315625, -27968273804713070235), (0, 0), (-22767585272904521359, -22767585272904521359)], #[(27968273804713070235, -9007856771433315625), (47685581033876716038, 43159234680790324683), (27968273804713070235, 9007856771433315625), (22767585272904521359, 0), (22767585272904521359, -22767585272904521359), (47685581033876716038, -43159234680790324683), (22767585272904521359, 22767585272904521359), (0, 0)]]]

def ai (k : Fin 19) (v t : Coord) : ℤ :=
  (((aTable.getD k.val #[]).getD (pos v) #[]).getD (pos t) 0)
def gi (k : Fin 19) (i j : Label) : GaussianPair :=
  (((gTable.getD k.val #[]).getD i.val #[]).getD j.val (0, 0))
def ac (k : Fin 19) (i : Label) (t : Coord) : GaussianPair :=
  (ai k (i,false) t, ai k (i,true) t)
def delta (k : Fin 19) (i j : Label) := Seeds.point k i - Seeds.point k j
def invResidual (k : Fin 19) (i j : Label) : GaussianPair :=
  (Seeds.scale*gDen, 0) - gmul (gconj (delta k i j)) (gi k i j)
def centreResidual (k : Fin 19) (i : Label) : GaussianPair :=
  gscale Seeds.scale (∑ j, gi k i j) - gscale gDen (Seeds.point k i)
def jacColumn (k : Fin 19) (i : Label) (t : Coord) : GaussianPair :=
  -gscale (gDen^2) (ac k i t) - ∑ j, gmul (gmul (gi k i j) (gi k i j))
    (gconj (ac k i t - ac k j t))
def jacEntry (k : Fin 19) (v t : Coord) :=
  if v = gauge then gDen^2 * ai k v t else part v.2 (jacColumn k v.1 t)
def jacError (k : Fin 19) (v t : Coord) :=
  (if v = t then gDen^2 * aDen else 0) - jacEntry k v t

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem inverse_small : ∀ k i j, |(gi k i j).1| + |(gi k i j).2| ≤ 2*gDen := by decide
theorem inverse_accurate : ∀ k i j, i ≠ j →
    (|(invResidual k i j).1| + |(invResidual k i j).2|)*1000000000000000000
      ≤ Seeds.scale*gDen := by decide
theorem inverse_diag_zero : ∀ k i, gi k i i = (0,0) := by decide
theorem center_accurate : ∀ k (v : Coord), |part v.2 (centreResidual k v.1)| * 10000000000000
    ≤ Seeds.scale*gDen := by decide
theorem gauge_data : ∀ k, (Seeds.point k 7).2 = 0 ∧
    (Seeds.point k 7).1 > Seeds.radius := by decide
theorem row_norm : ∀ k (v : Coord), (∑ t, |ai k v t|) ≤ 1000*aDen := by decide
private theorem jac_error_0 : ∀ v t, |jacError 0 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_1 : ∀ v t, |jacError 1 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_2 : ∀ v t, |jacError 2 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_3 : ∀ v t, |jacError 3 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_4 : ∀ v t, |jacError 4 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_5 : ∀ v t, |jacError 5 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_6 : ∀ v t, |jacError 6 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_7 : ∀ v t, |jacError 7 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_8 : ∀ v t, |jacError 8 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_9 : ∀ v t, |jacError 9 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_10 : ∀ v t, |jacError 10 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_11 : ∀ v t, |jacError 11 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_12 : ∀ v t, |jacError 12 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_13 : ∀ v t, |jacError 13 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_14 : ∀ v t, |jacError 14 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_15 : ∀ v t, |jacError 15 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_16 : ∀ v t, |jacError 16 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_17 : ∀ v t, |jacError 17 v t| * 1000 ≤ gDen^2*aDen := by decide
private theorem jac_error_18 : ∀ v t, |jacError 18 v t| * 1000 ≤ gDen^2*aDen := by decide

theorem jac_accurate (k : Fin 19) : ∀ v t, |jacError k v t| * 1000 ≤ gDen^2*aDen := by
  fin_cases k
  · exact jac_error_0
  · exact jac_error_1
  · exact jac_error_2
  · exact jac_error_3
  · exact jac_error_4
  · exact jac_error_5
  · exact jac_error_6
  · exact jac_error_7
  · exact jac_error_8
  · exact jac_error_9
  · exact jac_error_10
  · exact jac_error_11
  · exact jac_error_12
  · exact jac_error_13
  · exact jac_error_14
  · exact jac_error_15
  · exact jac_error_16
  · exact jac_error_17
  · exact jac_error_18

end EightVortex.Newton

end

section

/-! Explicit, derivative-free estimates for the reciprocal force on a complex disk. -/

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

end

section

/-! Interpret the integer certificates as rigorous bounds on real and complex data. -/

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

end

section

/-! An affine change of variables turns a small parameter ball into a subset
of its submitted physical box. The preconditioner need only satisfy the
verified estimates. Its invertibility is never assumed. -/

open scoped BigOperators ComplexConjugate
namespace EightVortex.Newton

abbrev Params := Coord → ℝ
def parameterBall : Set Params := Metric.closedBall 0 (1/1000000000000)

def move (k : Fin 19) (u : Params) (i : Label) : ℂ :=
  C k i + ∑ t, A k i t * (u t : ℂ)

@[simp] theorem move_zero (k : Fin 19) (i : Label) : move k 0 i = C k i := by simp [move]

theorem move_diff (k : Fin 19) (u v : Params) (i : Label) :
    move k u i - move k v i = ∑ t, A k i t * ((u t-v t : ℝ):ℂ) := by
  simp [move, mul_sub, Finset.sum_sub_distrib]

theorem dot_bound {ι} [Fintype ι] (x y : ι → ℝ) {m s : ℝ}
    (hm : (∑ t, |x t|) ≤ m) (hs : 0 ≤ s) (hy : ∀ t, |y t| ≤ s) :
    |∑ t, x t*y t| ≤ m*s := calc
  _ ≤ ∑ t, |x t*y t| := by
    simpa only [Real.norm_eq_abs] using (norm_sum_le Finset.univ (fun t : ι => x t*y t))
  _ ≤ ∑ t, |x t| * s := Finset.sum_le_sum fun t _ => by
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hy t) (abs_nonneg _)
  _ = (∑ t, |x t|)*s := (Finset.sum_mul ..).symm
  _ ≤ _ := mul_le_mul_of_nonneg_right hm hs

theorem coord_le_dist (u v : Params) (t : Coord) : |u t-v t| ≤ dist u v := by
  simpa only [Real.dist_eq] using dist_le_pi_dist u v t

theorem move_component (k : Fin 19) (u v : Params) (e : Coord) :
    |component e.2 (move k u e.1 - move k v e.1)| ≤ 1000 * dist u v := by
  rw [move_diff, component_sum]
  simp only [component_mul_real]
  exact dot_bound _ _ (A_row k e) dist_nonneg (coord_le_dist u v)

theorem move_norm (k : Fin 19) (u v : Params) (i : Label) :
    ‖move k u i - move k v i‖ ≤ 2000 * dist u v := by
  have x := move_component k u v (i,false)
  have y := move_component k u v (i,true)
  change |(move k u i - move k v i).re| ≤ _ at x
  change |(move k u i - move k v i).im| ≤ _ at y
  linarith [Complex.norm_le_abs_re_add_abs_im (move k u i - move k v i)]

theorem delta_move_norm (k : Fin 19) (u v : Params) (i j : Label) :
    ‖(move k u i-move k u j)-(move k v i-move k v j)‖ ≤ 4000*dist u v := calc
  _ = ‖(move k u i-move k v i)-(move k u j-move k v j)‖ := by congr 1; ring
  _ ≤ ‖move k u i-move k v i‖+‖move k u j-move k v j‖ := norm_sub_le .. 
  _ ≤ _ := by linarith [move_norm k u v i, move_norm k u v j]

theorem move_in_box (k : Fin 19) {u : Params} (hu : u ∈ parameterBall) :
    Seeds.InBox k (move k u) := by
  have hdist : dist u 0 ≤ 1/1000000000000 := hu
  have coord (i : Label) (b : Bool) :
      |(Seeds.scale:ℝ) * component b (move k u i) - ((part b (Seeds.point k i):ℤ):ℝ)| ≤
        (Seeds.radius:ℝ) := by
    have h := move_component k u 0 (i,b)
    simp only [move_zero, component_sub, C, component_quotient] at h
    have hs : (0:ℝ) < Seeds.scale := by norm_num [Seeds.scale]
    have eqn : (Seeds.scale:ℝ) * component b (move k u i) - ((part b (Seeds.point k i):ℤ):ℝ) =
        (Seeds.scale:ℝ) * (component b (move k u i)-((part b (Seeds.point k i):ℤ):ℝ)/Seeds.scale) := by
      field_simp
    rw [eqn, abs_mul, abs_of_pos hs]
    calc
      _ ≤ (Seeds.scale:ℝ)*(1000*dist u 0) := mul_le_mul_of_nonneg_left h hs.le
      _ ≤ _ := by norm_num [Seeds.scale, Seeds.radius] at *; linarith
  exact fun i => ⟨coord i false, coord i true⟩

theorem pair_at (k : Fin 19) {u : Params} (hu : u ∈ parameterBall) {i j : Label} (hne : i ≠ j) :
    move k u i - move k u j ≠ 0 ∧ ‖response (move k u i - move k u j)‖ ≤ 4 ∧
    ‖response (move k u i - move k u j) - G k i j‖ ≤ 40/1000000000 := by
  apply reciprocal_product_near (G_small k i j) (G_accurate k hne)
  have hh := delta_move_norm k u 0 i j
  simp only [move_zero] at hh
  have hdist : dist u 0 ≤ 1/1000000000000 := hu
  linarith

theorem positive_anchor (k : Fin 19) {z : Positions} (bz : Seeds.InBox k z) : 0 < (z 7).re := by
  have h := (abs_le.mp (bz 7).1).1
  have hh : (Seeds.radius:ℝ) < ((Seeds.point k 7).1:ℝ) := by exact_mod_cast (gauge_data k).2
  norm_num [Seeds.scale] at h
  linarith

end EightVortex.Newton

end

section

/-! A fixed point in each of nineteen parameter balls yields a physical equilibrium. -/

open scoped BigOperators ComplexConjugate NNReal
namespace EightVortex.Newton

private def deltaAt (k : Fin 19) (u : Params) (i j : Label) := move k u i-move k u j
private def raw (k : Fin 19) (u : Params) (i : Label) := force (move k u) i - move k u i

private theorem linear_action (k : Fin 19) (u v : Params) (i : Label) :
    (∑ t, J k i t * ((u t-v t : ℝ):ℂ)) =
    -(move k u i - move k v i) - ∑ j, (G k i j)^2*conj (deltaAt k u i j-deltaAt k v i j) := by
  have difference (j : Label) : deltaAt k u i j-deltaAt k v i j =
      ∑ t, (A k i t-A k j t)*((u t-v t : ℝ):ℂ) := calc
    _ = (move k u i-move k v i)-(move k u j-move k v j) := by unfold deltaAt; ring
    _ = _ := by simp only [move_diff, sub_mul, Finset.sum_sub_distrib]
  have double : (∑ t, (∑ j, (G k i j)^2 * conj (A k i t-A k j t)) * ((u t-v t:ℝ):ℂ)) =
      ∑ j, (G k i j)^2*conj (deltaAt k u i j-deltaAt k v i j) := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro j _
    rw [difference, map_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    rw [map_mul, Complex.conj_ofReal]
    ring
  simp only [J, sub_mul, neg_mul, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    double, move_diff]

private theorem raw_error (k : Fin 19) {u v : Params} (hu : u ∈ parameterBall)
    (hv : v ∈ parameterBall) (i : Label) :
    ‖raw k u i-raw k v i-(∑ t, J k i t*((u t-v t : ℝ):ℂ))‖ ≤ (1/100:ℝ)*dist u v := by
  let err (j : Label) := response (deltaAt k u i j) - response (deltaAt k v i j) +
    (G k i j)^2*conj (deltaAt k u i j-deltaAt k v i j)
  have each (j : Label) : ‖err j‖ ≤ (240/1000000000:ℝ)*(4000*dist u v) := by
    by_cases h : i=j
    · subst j
      simp [err, deltaAt, response, dist_nonneg]
    · obtain ⟨xu, _, ex⟩ := pair_at k hu h
      obtain ⟨xv, vy, ey⟩ := pair_at k hv h
      exact (reciprocal_secant xu xv (G_small k i j) vy ex ey).trans <|
        mul_le_mul_of_nonneg_left (delta_move_norm k u v i j) (by norm_num)
  have eqn : raw k u i-raw k v i-(∑ t, J k i t*((u t-v t : ℝ):ℂ)) = ∑ j, err j := by
    rw [linear_action]
    simp only [raw, force_reciprocal, err, deltaAt, response,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    ring
  rw [eqn]
  calc
    _ ≤ ∑ j, ‖err j‖ := norm_sum_le .. 
    _ ≤ ∑ _j : Label, (240/1000000000:ℝ)*(4000*dist u v) := Finset.sum_le_sum fun j _ => each j
    _ ≤ _ := by norm_num; linarith [dist_nonneg (x := u) (y := v)]

private theorem gauss_error (k : Fin 19) {u v : Params} (hu : u ∈ parameterBall)
    (hv : v ∈ parameterBall) (e : Coord) :
    |gaugedField (move k u) e - gaugedField (move k v) e - ∑ t, jac k e t*(u t-v t)|
        ≤ (1/100:ℝ)*dist u v := by
  by_cases h : e=gauge
  · subst e
    simp only [gaugedField, gauge, ↓reduceIte, jac]
    have hm := congrArg (component true) (move_diff k u v 7)
    simp only [component_sub, component_sum, component_mul_real] at hm
    change |component true (move k u 7)-component true (move k v 7)-
      ∑ t, component true (A k 7 t)*(u t-v t)| ≤ _
    rw [hm, sub_self, abs_zero]
    positivity
  · have est := (abs_component_le e.2 _).trans (raw_error k hu hv e.1)
    simpa only [component_sub, component_sum, component_mul_real, raw,
      gaugedField, jac, show (7,true) = gauge from rfl, if_neg h] using est

def step (k : Fin 19) (u : Params) : Params := fun i => u i-gaugedField (move k u) i

theorem step_lipschitz (k : Fin 19) {u v : Params} (hu : u ∈ parameterBall) (hv : v ∈ parameterBall) :
    dist (step k u) (step k v) ≤ (1/2:ℝ)*dist u v := by
  apply (dist_pi_le_iff (by positivity)).2
  intro e
  have rowsum : (∑ t : Coord, |(if e=t then 1 else 0)-jac k e t|) ≤ (16/1000:ℝ) := calc
    _ ≤ ∑ _t : Coord, (1/1000:ℝ) := Finset.sum_le_sum fun t _ => jac_close k e t
    _ = _ := by norm_num [Coord, Fintype.card_prod]
  have lelin := dot_bound _ (fun t => u t-v t) rowsum dist_nonneg (coord_le_dist u v)
  have delta_id : (∑ t, ((if e=t then 1 else 0)-jac k e t)*(u t-v t)) =
      (u e-v e) - ∑ t, jac k e t*(u t-v t) := by
    simp [sub_mul, Finset.sum_sub_distrib, ite_mul]
  rw [delta_id] at lelin
  set linear := ∑ t, jac k e t*(u t-v t)
  have rem := gauss_error k hu hv e
  change |gaugedField (move k u) e-gaugedField (move k v) e-linear| ≤ _ at rem
  change |u e-v e-linear| ≤ _ at lelin
  rw [Real.dist_eq]
  change |(u e-gaugedField (move k u) e)-(v e-gaugedField (move k v) e)| ≤ _
  calc
    _ = |(u e-v e-linear)-(gaugedField (move k u) e-gaugedField (move k v) e-linear)| := by congr 1; ring
    _ ≤ _ := (abs_sub ..).trans (by linarith [dist_nonneg (x := u) (y := v)])

theorem centre_residual (k : Fin 19) : dist (step k 0) 0 ≤ 1/5000000000000 := by
  apply (dist_pi_le_iff (by norm_num)).2
  intro e
  simp only [step, Pi.zero_apply, zero_sub, Real.dist_eq, sub_zero, abs_neg]
  by_cases h : e = gauge
  · subst e
    simp [gaugedField, gauge, move_zero, C, ← Complex.ofReal_intCast, embed, (gauge_data k).1]
  · have each (j : Label) :
        ‖response (C k e.1-C k j) - G k e.1 j‖ ≤ 4/1000000000000000000 := by
      by_cases he : e.1 = j
      · subst j; norm_num [G_diag, response]
      · have hh := (reciprocal_error (G_small k e.1 j) (G_accurate k he) (by norm_num)).2.2
        linarith
    have d : ‖∑ j, (response (C k e.1-C k j)-G k e.1 j)‖ ≤ 32/1000000000000000000 := calc
      _ ≤ ∑ j, ‖response (C k e.1-C k j)-G k e.1 j‖ := norm_sum_le ..
      _ ≤ ∑ _j : Label, (4/1000000000000000000:ℝ) := Finset.sum_le_sum fun j _ => each j
      _ = _ := by norm_num
    have hh := (abs_component_le e.2 _).trans d
    rw [Finset.sum_sub_distrib, component_sub] at hh
    have hc := C_error k e
    rw [component_sub] at hc
    have sumest := (abs_add_le
      (component e.2 (∑ j, response (C k e.1-C k j))-component e.2 (∑ j, G k e.1 j))
      (component e.2 (∑ j, G k e.1 j)-component e.2 (C k e.1)))
    simp only [sub_add_sub_cancel] at sumest
    change |gaugedField (move k 0) e| ≤ _
    simp only [gaugedField, show (7,true) = gauge from rfl, if_neg h, force_reciprocal,
      move_zero, component_sub]
    change |component e.2 (∑ j, response (C k e.1-C k j))-component e.2 (C k e.1)| ≤ _
    linarith

theorem physical_box_root (k : Fin 19) : ∃ z : Positions, UnitEquilibrium z ∧ Seeds.InBox k z := by
  have zero_mem : (0 : Params) ∈ parameterBall := Metric.mem_closedBall_self (by norm_num)
  have maps : Set.MapsTo (step k) parameterBall parameterBall := by
    intro u hu
    have hd : dist u 0 ≤ 1/1000000000000 := hu
    show dist (step k u) 0 ≤ 1/1000000000000
    linarith [dist_triangle (step k u) (step k 0) 0, step_lipschitz k hu zero_mem, centre_residual k]
  have contract : ContractingWith (1/2 : ℝ≥0) (maps.restrict (step k) parameterBall parameterBall) := by
    refine ⟨by norm_num, lipschitzWith_iff_dist_le_mul.mpr ?_⟩
    intro x y
    simp only [Subtype.dist_eq, Set.MapsTo.val_restrict_apply, NNReal.coe_div, NNReal.coe_one,
      NNReal.coe_ofNat]
    exact step_lipschitz k x.property y.property
  obtain ⟨u, hu, hfix, _, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete maps contract zero_mem (edist_ne_top _ _)
  have allzero (e : Coord) : gaugedField (move k u) e = 0 := by
    have hx := congrFun hfix.eq e
    change u e-gaugedField (move k u) e = u e at hx
    linarith
  have hi : Function.Injective (move k u) := by
    intro i j eqn
    by_contra ne
    exact (pair_at k hu ne).1 (sub_eq_zero.mpr eqn)
  exact ⟨move k u, unit_of_gauged hi (positive_anchor k (move_in_box k hu)) allzero, move_in_box k hu⟩

/-- Unconditional lower bound for the exact physical quotient of the problem. -/
theorem at_least_nineteen : Nonempty (Fin 19 ↪ Shape) := Seeds.nineteen_of_box_roots physical_box_root

end EightVortex.Newton

end

section

/-! Necessary integer tests for anchor images of a symmetry of a physical root. -/

open scoped BigOperators
namespace EightVortex.Orbits
open EightVortex.Newton

def oriented (e : Bool) (p : GaussianPair) := if e then gconj p else p
def close (p q : GaussianPair) : Prop :=
  |p.1-q.1| ≤ 100*Seeds.scale*Seeds.radius ∧ |p.2-q.2| ≤ 100*Seeds.scale*Seeds.radius
instance (p q : GaussianPair) : Decidable (close p q) := inferInstanceAs (Decidable (_ ∧ _))

def possible (k : Fin 19) (m : Bool × Label) : Prop :=
  let p := Seeds.point k
  Seeds.scale ≤ |(p m.2).1| + |(p m.2).2| ∧
  ∀ i : Label, ∃ j : Label, close (gmul (p m.2) (oriented m.1 (p i)))
    (gmul (oriented m.1 (p 7)) (p j))
instance (k m) : Decidable (possible k m) := inferInstanceAs (Decidable (_ ∧ _))

def anchors (k : Fin 19) := Finset.univ.filter (possible k)
def orbitSize (k : Fin 19) := 80640 / (anchors k).card

set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem seed_magnitudes : ∀ k i, |(Seeds.point k i).1| + |(Seeds.point k i).2| ≤ 8*Seeds.scale := by decide
theorem anchor_large : ∀ k, 3*Seeds.scale+2*Seeds.radius ≤ 2*(Seeds.point k 7).1 := by decide
theorem anchor_counts : ∀ k, 0 < (anchors k).card ∧
    orbitSize k * (anchors k).card = 80640 := by decide
theorem total_orbit_size : ∑ k, orbitSize k = 595440 := by decide
theorem chiral_anchor_excluded :
    ∀ i : Label, ¬ possible 7 (true,i) := by decide
theorem eighth_proper_anchor : ∀ i : Label, possible 7 (false,i) → i=7 := by decide

end EightVortex.Orbits

end

section

/-! Certified necessary conditions on full symmetries of any root in a seed box. -/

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

end

section

/-! How many distinctly labeled configurations the nineteen real roots already occupy. -/

open scoped BigOperators
namespace EightVortex.Orbits
open EightVortex.Newton
local instance : DecidableEq Labelled := Classical.decEq _

def listed (k : Fin 19) : Positions := (physical_box_root k).choose
theorem listed_unit (k : Fin 19) : UnitEquilibrium (listed k) := (physical_box_root k).choose_spec.1
theorem listed_box (k : Fin 19) : Seeds.InBox k (listed k) := (physical_box_root k).choose_spec.2
def listedShape (k : Fin 19) : Shape := Quotient.mk shapeSetoid ⟨listed k, (listed_unit k).isEquilibrium⟩

theorem listed_injective : Function.Injective listedShape := by
  intro i j h
  by_contra ne
  exact Seeds.boxes_distinguish ne (listed_unit i) (listed_unit j) (listed_box i) (listed_box j)
    (Quotient.exact h)

abbrev Labelling := Equiv.Perm Label × Bool
def displayed (k : Fin 19) (s : Labelling) : Equilibrium :=
  ⟨fun i => orient s.2 (listed k (s.1 i)), (unit_relabel (listed_unit k) s.2 s.1).isEquilibrium⟩
def labelled (k : Fin 19) (s : Labelling) : Labelled := Quotient.mk labelledSetoid (displayed k s)
def marker (base s : Labelling) : Bool × Label := (s.2.xor base.2, s.1 (base.1.symm 7))

private theorem transport {k : Fin 19} {base s : Labelling} (same : labelled k base = labelled k s) :
    ∃ a : ℂ, ∀ i, listed k (s.1 (base.1.symm i)) = a*orient (s.2.xor base.2) (listed k i) := by
  obtain ⟨a, b, _, h⟩ : LabelEquivalent (displayed k base) (displayed k s) := Quotient.exact same
  have ctr := congrArg centre (funext h)
  have cbase : centre (displayed k base).val = 0 := (unit_relabel (listed_unit k) _ _).2.1
  have cs : centre (displayed k s).val = 0 := (unit_relabel (listed_unit k) _ _).2.1
  rw [cs, centre_affine, cbase, mul_zero, zero_add] at ctr
  subst b
  refine ⟨orient s.2 a, fun i => ?_⟩
  have hh := congrArg (orient s.2) (h (base.1.symm i))
  change orient s.2 (orient s.2 (listed k (s.1 (base.1.symm i)))) =
    orient s.2 (a*orient base.2 (listed k (base.1 (base.1.symm i)))+0) at hh
  simpa only [orient_involutive, base.1.apply_symm_apply, add_zero, orient_mul, orient_comp] using hh

private theorem marker_possible {k : Fin 19} {base s : Labelling}
    (same : labelled k base = labelled k s) : possible k (marker base s) := by
  obtain ⟨a, ha⟩ := transport same
  exact symmetry_anchor (listed_unit k) (listed_box k) (base.1.symm.trans s.1) _ a ha

private theorem marker_inj {k : Fin 19} {base s t : Labelling}
    (hs : labelled k base = labelled k s) (ht : labelled k base = labelled k t)
    (hm : marker base s = marker base t) : s=t := by
  have m1 : s.2.xor base.2 = t.2.xor base.2 := congrArg Prod.fst hm
  have m2 : s.1 (base.1.symm 7) = t.1 (base.1.symm 7) := congrArg Prod.snd hm
  have hb : s.2=t.2 := by cases he : base.2 <;> simpa [he] using m1
  obtain ⟨a, ha⟩ := transport hs
  obtain ⟨b, hb'⟩ := transport ht
  have anchor_ne : listed k 7 ≠ 0 := by
    intro he
    have happy := positive_anchor k (listed_box k)
    rw [he] at happy
    exact (lt_irrefl 0) happy
  have ab : a=b := by
    apply mul_right_cancel₀ (orient_ne_zero (s.2.xor base.2) anchor_ne)
    rw [← ha, m1, ← hb', m2]
  refine Prod.ext (Equiv.ext fun i => (listed_unit k).1 ?_) hb
  have hfirst := ha (base.1 i)
  have hsecond := hb' (base.1 i)
  rw [ab, m1] at hfirst
  simpa using hfirst.trans hsecond.symm

/- Keep reduction from enumerating all 80,640 permutations and reflections during
type checking. Its equality to the full finite set is used in the cardinality proof. -/
private def allFrames : Finset Labelling :=
  Classical.choose (show ∃ s : Finset Labelling, s = Finset.univ from ⟨_, rfl⟩)
private theorem allFrames_eq : allFrames = Finset.univ :=
  Classical.choose_spec (show ∃ s : Finset Labelling, s = Finset.univ from ⟨_, rfl⟩)

def orbit (k : Fin 19) : Finset Labelled := by
  classical
  exact allFrames.image (labelled k)

private theorem in_orbit (k : Fin 19) (l : Labelled) :
    l ∈ orbit k ↔ ∃ s : Labelling, s ∈ allFrames ∧ labelled k s = l := by
  unfold orbit
  exact Finset.mem_image (s := allFrames) (f := labelled k) (b := l)

theorem orbit_card (k : Fin 19) : orbitSize k ≤ (orbit k).card := by
  classical
  have fiber (l : Labelled) (hl : l ∈ allFrames.image (labelled k)) :
      (allFrames.filter (fun s => labelled k s = l)).card ≤ (anchors k).card := by
    obtain ⟨base, _, rfl⟩ : ∃ s : Labelling, s ∈ allFrames ∧ labelled k s = l :=
      (in_orbit k l).mp hl
    apply Finset.card_le_card_of_injOn (marker base)
    · intro s hs
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, marker_possible (k := k) (base := base)
        (s := s) ((Finset.mem_filter.mp hs).2.symm)⟩
    · intro s hs t ht eqn
      exact marker_inj (k := k) (base := base) (s := s) (t := t)
        ((Finset.mem_filter.mp hs).2.symm) ((Finset.mem_filter.mp ht).2.symm) eqn
  have h := Finset.card_le_mul_card_image allFrames (anchors k).card fiber
  have total : Fintype.card Labelling = 80640 := by
    norm_num [Labelling, Fintype.card_prod, Fintype.card_perm, Nat.factorial]
  have count : allFrames.card = 80640 := (congrArg Finset.card allFrames_eq).trans total
  rw [count] at h
  change 80640 ≤ (anchors k).card * (orbit k).card at h
  apply Nat.le_of_mul_le_mul_left _ (anchor_counts k).1
  calc (anchors k).card * orbitSize k = 80640 := by rw [mul_comm, (anchor_counts k).2]
    _ ≤ _ := h

theorem orbit_shape {k : Fin 19} {l : Labelled} (hl : l ∈ orbit k) : shapeOf l = listedShape k := by
  classical
  obtain ⟨s, _, rfl⟩ : ∃ s : Labelling, s ∈ allFrames ∧ labelled k s = l :=
    (in_orbit k l).mp hl
  apply Quotient.sound (s := shapeSetoid)
  apply similar_symm
  exact ⟨s.1, 1, 0, s.2, one_ne_zero, fun i => by simp [displayed]⟩

def occupied : Finset Labelled := by
  classical
  exact Finset.univ.biUnion orbit

/-- Unconditional, on the physical quotient with labels and chirality retained. -/
theorem occupied_lower : 595440 ≤ occupied.card := by
  classical
  have disjoint : (↑(Finset.univ : Finset (Fin 19)) : Set (Fin 19)).PairwiseDisjoint orbit := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro l hi hj
    change l ∈ orbit i at hi
    change l ∈ orbit j at hj
    exact ne (listed_injective ((orbit_shape (k := i) (l := l) hi).symm.trans
      (orbit_shape (k := j) (l := l) hj)))
  unfold occupied
  rw [Finset.card_biUnion disjoint, ← total_orbit_size]
  exact Finset.sum_le_sum fun i _ => orbit_card i

/-- If a future global proof caps the labeled universe at 595440, the formal
classification follows for these particular nineteen physical representatives. -/
theorem complete_of_labelled_cap [Fintype Labelled] (cap : Fintype.card Labelled ≤ 595440) :
    Function.Bijective listedShape := by
  classical
  have full : occupied = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    (by rw [Finset.card_univ]; exact cap.trans occupied_lower)
  refine ⟨listed_injective, fun s => ?_⟩
  obtain ⟨l, rfl⟩ := shapeOf_surjective s
  have hl : l ∈ occupied := by rw [full]; exact Finset.mem_univ _
  obtain ⟨k, _, hk⟩ : ∃ k : Fin 19, k ∈ Finset.univ ∧ l ∈ orbit k :=
    (Finset.mem_biUnion (s := Finset.univ) (t := orbit) (b := l)).mp hl
  exact ⟨k, (orbit_shape (k := k) (l := l) hk).symm⟩

/-- The eighth certified root has no mirror symmetry, even after relabeling. -/
theorem eighth_is_chiral (π : Equiv.Perm Label) (a : ℂ) :
    ¬ (∀ i, listed 7 (π i) = a*orient true (listed 7 i)) := by
  intro h
  exact chiral_anchor_excluded (π 7) (symmetry_anchor (listed_unit 7) (listed_box 7) π true a h)

/-- Only the identity similarity takes the eighth certified configuration to itself. -/
theorem eighth_asymmetric (π : Equiv.Perm Label) (e : Bool) (a b : ℂ)
    (h : ∀ i, listed 7 (π i) = a*orient e (listed 7 i)+b) :
    e=false ∧ a=1 ∧ b=0 ∧ π=Equiv.refl Label := by
  have c0 := (listed_unit 7).2.1
  have lhs : centre (fun i => listed 7 (π i)) = 0 := by
    change centre (fun i => orient false (listed 7 (π i))) = 0
    rw [centre_orient, c0, orient_zero]
  have oriented_centre : centre (fun i => orient e (listed 7 i)) = 0 := by
    change centre (fun i => orient e (listed 7 ((Equiv.refl Label) i))) = 0
    rw [centre_orient, c0, orient_zero]
  have ctr := congrArg centre (funext h)
  rw [lhs, centre_affine, oriented_centre, mul_zero, zero_add] at ctr
  subst b
  simp only [add_zero] at h
  cases e
  · have anchor := eighth_proper_anchor (π 7) (symmetry_anchor (listed_unit 7) (listed_box 7) π false a h)
    have ha := h 7
    rw [anchor] at ha
    change listed 7 7 = a*listed 7 7 at ha
    have hn : listed 7 7 ≠ 0 := by
      intro eqn
      have hh := positive_anchor 7 (listed_box 7)
      rw [eqn] at hh
      exact (lt_irrefl 0) hh
    have eq1 : a=1 := mul_right_cancel₀ hn (ha.symm.trans (one_mul _).symm)
    refine ⟨rfl, eq1, rfl, Equiv.ext (fun i => (listed_unit 7).1 ?_)⟩
    simpa [eq1, orient] using h i
  · exact False.elim (eighth_is_chiral π a h)

end EightVortex.Orbits

end

section

/-! The normalized holomorphic chart used by the global counting argument. -/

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

end

section

/-! Precise remaining global obligations for the unrestricted counting proof. -/

namespace EightVortex
open Chart Orbits

/-- The entire finite complex zero set and the budget consumed by critical
points at infinity fit together in the generic degree. This is an open obligation. -/
def GlobalCapacity : Prop := Nonempty ((ComplexRoot ⊕ Fin 3386880) ↪ Fin 70732080)

/-- Two disjoint collections of finite chart roots, of the stated sizes, carry
no physical solution. This is an open obligation. -/
def NonphysicalExclusions : Prop :=
  Nonempty ((Fin 9838080 ⊕ Fin 56911680) ↪ NonphysicalRoot)

/-- A proof of these two geometrically specified bounds would settle the exact
list with the particular nineteen box representatives constructed in this project. -/
theorem complete_if_global_bounds (global : GlobalCapacity) (excluded : NonphysicalExclusions) :
    Function.Bijective listedShape := by
  classical
  obtain ⟨g⟩ := global
  obtain ⟨e⟩ := excluded
  have : Finite ComplexRoot := Finite.of_injective (fun l : ComplexRoot => g (Sum.inl l))
    (g.injective.comp Sum.inl_injective)
  let _ : Fintype ComplexRoot := Fintype.ofFinite _
  have : Finite Labelled := Finite.of_injective physicalEquiv physicalEquiv.injective
  let _ : Fintype Labelled := Fintype.ofFinite _
  have hc := Fintype.card_le_of_embedding g
  have he := Fintype.card_le_of_embedding e
  have split := Fintype.card_congr (Equiv.sumCompl (fun s : ComplexRoot => IsEquilibrium s.val))
  have hp := Fintype.card_congr physicalEquiv
  simp only [Fintype.card_sum, Fintype.card_fin] at hc he split
  change Fintype.card PhysicalRoot + Fintype.card NonphysicalRoot = Fintype.card ComplexRoot at split
  apply complete_of_labelled_cap
  omega

theorem exact_if_global_bounds (global : GlobalCapacity) (excluded : NonphysicalExclusions) :
    ExactlyNineteen :=
  ⟨(Equiv.ofBijective listedShape (complete_if_global_bounds global excluded)).symm⟩

end EightVortex

end

section

/-! Two exact equilibria, using finite symmetry groups instead of numerical seeds. -/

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

end

section

/-! Finite combinatorics of the boundary argument. Analytic multiplicities
of zeros are separate obligations. -/

namespace EightVortex.Boundary

/-- All positive ordered compositions with a bounded length. Repeated block
sizes and both orders of the two partitions are allowed. -/
def compositions : ℕ → ℕ → List (List ℕ)
  | 0, n => if n=0 then [[]] else []
  | fuel+1, n => if n=0 then [[]] else
      (List.range n).flatMap fun i => (compositions fuel (n-(i+1))).map ((i+1) :: ·)

theorem contains_composition (p : List ℕ) (hp : ∀ a ∈ p, 0 < a)
    (fuel : ℕ) (hlen : p.length ≤ fuel) : p ∈ compositions fuel p.sum := by
  induction p generalizing fuel with
  | nil => cases fuel <;> simp [compositions]
  | cons a ps ih =>
    have ha := hp a (by simp)
    cases fuel with
    | zero => simp at hlen
    | succ n =>
      have hh : a + ps.sum ≠ 0 := by omega
      have hr : a-1 < a+ps.sum := by omega
      have hps := ih (fun b hb => hp b (by simp [hb])) n (by simpa using hlen)
      rw [List.sum_cons, compositions, if_neg hh]
      simp only [List.mem_flatMap, List.mem_range, List.mem_map]
      refine ⟨a-1, hr, ps, ?_, ?_⟩
      · simpa [show a-1+1=a by omega] using hps
      · simp [show a-1+1=a by omega]

theorem length_le_sum (p : List ℕ) (h : ∀ a ∈ p, 0 < a) : p.length ≤ p.sum := by
  induction p with
  | nil => simp
  | cons a ps ih =>
    have ha := h a (by simp)
    have hps := ih (fun b hb => h b (by simp [hb]))
    simp only [List.length_cons, List.sum_cons]
    omega

def pairs (p : List ℕ) : ℕ := (p.map fun n => n.choose 2).sum
def extreme (p q : List ℕ) := (p=List.replicate 8 1 ∧ q=[8]) ∨ (q=List.replicate 8 1 ∧ p=[8])
def columns (p q : List ℕ) := q.length=2 ∧ ∀ x ∈ p, 8 ∣ x*q.headD 0
def exceptional (p q : List ℕ) := ((p=[2,6] ∨ p=[6,2]) ∧ q=[4,4]) ∨
    ((q=[2,6] ∨ q=[6,2]) ∧ p=[4,4])
instance (p q) : Decidable (extreme p q) := inferInstanceAs (Decidable (_ ∨ _))
instance (p q) : Decidable (columns p q) := inferInstanceAs (Decidable (_ ∧ _))
instance (p q) : Decidable (exceptional p q) := inferInstanceAs (Decidable (_ ∨ _))

private def cutsOK (p q : List ℕ) := pairs p+pairs q=28 → ¬extreme p q →
    (p.length=2 ∨ q.length=2) ∧ ((columns p q ∨ columns q p) → exceptional p q)
private instance (p q) : Decidable (cutsOK p q) := inferInstanceAs (Decidable (_ → _ → _ ∧ _))

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem checked_cuts : ∀ p ∈ compositions 8 8, ∀ q ∈ compositions 8 8, cutsOK p q := by decide

/-- A pair-count cut has a two-block side unless it is extreme. Proportional
intersection counts then force precisely the 2+6 versus 4+4 pattern. -/
theorem partition_cut (p q : List ℕ) (hp : ∀ a ∈ p, 0<a) (hq : ∀ a ∈ q, 0<a)
    (ps : p.sum=8) (qs : q.sum=8) (sum_pairs : pairs p+pairs q=28) (internal : ¬extreme p q) :
    (p.length=2 ∨ q.length=2) ∧ ((columns p q ∨ columns q p) → exceptional p q) := by
  have member (s : List ℕ) (pos : ∀ a ∈ s, 0<a) (sm : s.sum=8) : s ∈ compositions 8 8 := by
    have l := length_le_sum s pos
    simpa [sm] using contains_composition s pos 8 (by omega)
  exact checked_cuts p (member p hp ps) q (member q hq qs) sum_pairs internal

/-- Flags select a pair, three of the six other labels, and an orientation.
Each of the two six-row orders has four assignments of three-site permutations
in the two rows and columns. Matched assignments fix the fourth permutation. -/
def flagCount := 2 * (8:ℕ).choose 2 * (6:ℕ).choose 3
abbrev RankPerm := Equiv.Perm (Fin 3)
abbrev Assignments := Bool × RankPerm × RankPerm × RankPerm × RankPerm
abbrev Matched := Bool × RankPerm × RankPerm × RankPerm

theorem chart_budget_arithmetic :
    flagCount*(Fintype.card Assignments + Fintype.card Matched) = 3386880 := by
  norm_num [flagCount, Assignments, Matched, RankPerm, Fintype.card_prod, Fintype.card_perm,
    Nat.factorial, Nat.choose]

end EightVortex.Boundary

end

/-! Verified results and the local proposal for the site's formal target. -/

namespace OMA.Physics.relative_equilibria_eight_identical_point_vortices

/-- Proposed settlement statement, pending maintainer review. -/
def Statement : Prop := EightVortex.ExactlyNineteen

/-- Nineteen pairwise inequivalent physical configurations exist. -/
theorem at_least_nineteen : Nonempty (Fin 19 ↪ EightVortex.Shape) :=
  EightVortex.Newton.at_least_nineteen

end OMA.Physics.relative_equilibria_eight_identical_point_vortices

#print axioms OMA.Physics.relative_equilibria_eight_identical_point_vortices.at_least_nineteen
#print axioms EightVortex.Newton.physical_box_root
#print axioms EightVortex.Seeds.boxes_distinguish
#print axioms EightVortex.Orbits.occupied_lower
#print axioms EightVortex.Orbits.eighth_asymmetric
#print axioms EightVortex.Chart.physicalEquiv
#print axioms EightVortex.normalize
#print axioms EightVortex.two_distinct_shapes
#print axioms EightVortex.Boundary.partition_cut
#print axioms EightVortex.Boundary.chart_budget_arithmetic
#print axioms EightVortex.Orbits.complete_of_labelled_cap
#print axioms EightVortex.complete_if_global_bounds
#print axioms EightVortex.exact_if_global_bounds
