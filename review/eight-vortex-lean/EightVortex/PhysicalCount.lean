import EightVortex.Counting
import EightVortex.Symmetry
import Mathlib.Data.Fintype.Perm

/-! How many distinctly labeled configurations the nineteen real roots already occupy. -/

noncomputable section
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
