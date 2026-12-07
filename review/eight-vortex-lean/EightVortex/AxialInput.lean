import EightVortex.ChartIdentities
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-! Integer-only certificate data can be checked independently of analysis. -/
open scoped BigOperators
namespace EightVortex.Axial

abbrev D : ℤ := 10^120
abbrev P : ℤ := 10^32

/-- The two omitted rows and the remaining six are supplied for each solution.
All data are integers in the fixed units D or P. -/
structure Cert where
  coordinates : Array ℤ
  change : Array ℤ
  reciprocals : Array ℤ
  rows : Fin 6 → Fin 8
  missing : Fin 8 × Fin 8

def pos (c : Cert) (w : Bool) (i : Fin 8) : ℤ :=
  c.coordinates.getD ((if w then 8 else 0)+i.val) 0

def mat (c : Cert) (w : Bool) (i : Fin 8) (j : Fin 14) : ℤ :=
  if !w && (i.val=0 || i.val=7) then 0 else
    c.change.getD (((if w then i.val+6 else i.val-1)*14)+j.val) 0

def inner (i : Fin 14) : Fin 6 := ⟨(i.val-8)%6, Nat.mod_lt _ (by decide)⟩
def tag (i : Fin 14) : Bool := decide (8 ≤ i.val)
def label (c : Cert) (i : Fin 14) : Fin 8 :=
  if tag i then c.rows (inner i) else ⟨i.val%8,Nat.mod_lt _ (by decide)⟩

def diff (c : Cert) (i : Fin 14) (t : Fin 7) : ℤ :=
  pos c (tag i) (label c i) - pos c (tag i) ((label c i).succAbove t)
def slope (c : Cert) (i : Fin 14) (t : Fin 7) (j : Fin 14) : ℤ :=
  mat c (tag i) (label c i) j - mat c (tag i) ((label c i).succAbove t) j
def recip (c : Cert) (i : Fin 14) (t : Fin 7) : ℤ := c.reciprocals.getD (i.val*7+t.val) 0
def base8 (c : Cert) (i : Fin 14) : ℤ :=
  (if tag i then ∑ k, pos c false k else 0) - 8*pos c (!(tag i)) (label c i)
def lin8 (c : Cert) (i j : Fin 14) : ℤ :=
  (if tag i then ∑ k, mat c false k j else 0) - 8*mat c (!(tag i)) (label c i) j

def centreResidual (c : Cert) (i : Fin 14) := base8 c i + 8*∑ t, recip c i t
def jacResidual (c : Cert) (i j : Fin 14) :=
  ((if i=j then 8*P else 0) - lin8 c i j)*D^2 +
    8*∑ t, (recip c i t)^2*slope c i t j

def Arithmetic (c : Cert) : Prop :=
  (∀ i t j, |slope c i t j| ≤ 10^8*P) ∧
  (∀ i t, |recip c i t| ≤ 10^8*D ∧ |D^2-diff c i t*recip c i t| *10^100 ≤ D^2) ∧
  (∀ i, |centreResidual c i| *10^60 ≤ 8*D) ∧
  (∀ i j, |jacResidual c i j| *1000 ≤ 8*P*D^2)
instance (c : Cert) : Decidable (Arithmetic c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

def Layout (c : Cert) : Prop :=
  pos c false 0=0 ∧ pos c false 7=D ∧ c.missing.1 ≠ c.missing.2 ∧
  (∀ i, i ≠ c.missing.1 → i ≠ c.missing.2 → ∃ j, c.rows j=i) ∧
  (∀ w i j, |mat c w i j| ≤ 10^8*P) ∧
  (∀ i j : Fin 8, i<j → pos c false i + 10^108 < pos c false j) ∧
  (∀ i j : Fin 8, i≠j → 10^108 < |pos c true i-pos c true j|) ∧
  (∃ i j : Fin 8, i<j ∧ pos c true j + 10^108 < pos c true i)
instance (c : Cert) : Decidable (Layout c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

end EightVortex.Axial
