module

public import Proofs.BeeKEM.Security.PhaseLearningMass
public import Proofs.BeeKEM.Security.CommonPackProfile

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (throughRow)
open Pack.Keyed (Policy)

variable {P : Suite} {n m q h w t : Nat}

structure Rule (P : Suite) (m q h : Nat) where
  initial : (u : User m) → ({a : User m // a < u} → P.PK) → Bool
  read : (s : Wide.Slot q) → (User m → P.PK) →
    ({i : Wide.Slot q // i < s} → Fin h → P.PK) → List (Query (User m)) → Bool

def Rule.constant (P : Suite) (h : Nat) (D : Mask m q) : Rule P m q h where
  initial u _ := D.initial u
  read s _ _ _ := D.row s

def Rule.selected (R : Rule P m q h) (T : Table P m q h) (v : Transcript (User m)) : Mask m q where
  initial u := R.initial u (fun a ↦ T (Wide.init a.val))
  row s := R.read s (fun u ↦ T (Wide.init u)) (fun a l ↦ T (focus a.val l)) (throughRow s v.log)

theorem Rule.selected_constant (D : Mask m q) (T : Table P m q h) (v : Transcript (User m)) :
    (Rule.constant P h D).selected T v = D := rfl

abbrev Pool (P : Suite) (m q h w : Nat) := Fin w → Rule P m q h
abbrev Options (P : Suite) (m q h w : Nat) := (Wide.Slot q → P.PK) → Pool P m q h w

def select (pw : 0 < w) (t : Nat) (i : Nat) : Fin t → Fin w :=
  finFunctionFinEquiv.symm ⟨i % (w^t),Nat.mod_lt i (Nat.pow_pos pw)⟩

theorem select_eq (pw : 0 < w) (s : Fin (w^t)) :
    select pw t s.val = list (id : Fin w → Fin w) s := by
  simp only [select,Nat.mod_eq_of_lt s.isLt]
  rfl

def bundle (R : Pool P m q h w) (pw : 0 < w) (pt : 0 < t) (i : Nat) :
    Policy P m q h t where
  pos := pt
  slice := throughRow
  causal := Pack.causal_through
  use := Common.all m
  initial j := (R (select pw t i j)).initial
  read j := (R (select pw t i j)).read

variable (R : Options P m q h w) (pw : 0 < w) (pt : 0 < t)
    (k : Nat) (x : Draw P m q h) (v : Transcript (User m))

def family (i : Nat) : Policy.Family P m q h t := fun tags ↦ bundle (R tags) pw pt i

def covers (a : Fin w) : Prop :=
  ValidMask (Common.all m) k v ((R (Derived.tags x) a).selected (table x) v)

theorem qualifies (s : Fin (w^t)) :
    (Policy.profile (family R pw pt s.val) x).Qualifies k v ↔
      ∃ j, covers R k x v (list id s j) := by
  rw [← select_eq pw s]
  rfl

end Proofs.BeeKEM.Security.Live.Phase.Learning
