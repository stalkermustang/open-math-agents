import EightVortex.Geometry
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum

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
