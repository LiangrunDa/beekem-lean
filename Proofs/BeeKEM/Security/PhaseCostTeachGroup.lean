module

public import Proofs.BeeKEM.Security.PhaseCostTeachFamily
public import Proofs.BeeKEM.Security.PhaseLearningSteady
public import Proofs.BeeKEM.Security.CommonPackFeatureRenewCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode close close_value closeBound close_steps close_poly)

open Cost (scanBound scan_poly someOf someOf_steps)
open Select.Meter (first first_value first_steps)
open Select.Meter.Log (some_value)
open Compile (AccessCode unrestricted Checker)

structure Grouping (m q B : Nat) where
  pos : 0 < B
  group : Trace m → Fin B
  run : Trace m → Tick (Fin B)
  correct : ∀ v, (run v).value = group v
  stable : ∀ ⦃x v⦄, Steady q x v → group x = group v

def Grouping.Within {m q B : Nat} (D : Grouping m q B) (p : Nat) :=
  ∀ v, v.log.length ≤ q+1 → ViewBound v.log (q+1) → (D.run v).steps ≤ p

namespace Group

variable {m q B W p : Nat}

def one (m q : Nat) : Grouping m q 1 where
  pos := Nat.one_pos
  group _ := 0
  run _ := ⟨0,1⟩
  correct _ := rfl
  stable _ _ _ := rfl

theorem one_within (m q : Nat) : (one m q).Within 1 := fun _ _ _ ↦ le_rfl

def asked (xs : List (Query (User m))) : Fin (m+2) :=
  match xs.find? Query.isChallenge with
  | some (.challenge a _ _) => a.succ
  | _ => 0

theorem asked_first (pre ys : List (Query (User m))) (a : User m) (c i : Nat)
    (clear : challengeCount pre = 0) : asked (pre ++ .challenge a c i :: ys) = a.succ := by
  induction pre with
  | nil => rfl
  | cons r pre ih =>
    rw [challengeCount_cons] at clear
    have no : r.isChallenge = false := by cases h : r.isChallenge <;> simp_all
    simpa only [asked,List.cons_append,List.find?_cons,no,Bool.false_eq_true,↓reduceIte]
      using ih (by omega)

def requester (m q : Nat) : Grouping m q (m+2) where
  pos := Nat.succ_pos _
  group v := asked v.log
  run v :=
    let r := Select.Meter.first (fun a : Query (User m) ↦ ⟨a.isChallenge,2⟩) v.log
    ⟨match r.value with
      | some (.challenge a _ _) => a.succ
      | _ => 0,r.steps+4⟩
  correct _ := by simp only [first_value,asked]
  stable x v h := by
    rcases h.paired with ⟨rfl,_⟩ | ⟨e,pre,u,c,i,left,right,agree,_,a,b⟩
    · rfl
    rw [a,b,asked_first _ _ _ _ _ agree.quiet,asked_first _ _ _ _ _ agree.quiet]

theorem requester_within (m q : Nat) : (requester m q).Within (scanBound (q+1) 2+4) :=
  fun _ len _ ↦ Nat.add_le_add_right
    (first_steps (test := fun a : Query (User m) ↦ ⟨a.isChallenge,2⟩) len fun _ _ ↦ le_rfl) 4

def target (q : Nat) (x : Trace m) : Option (Wide.Slot q) :=
  (List.finRange (q+1)).find? (Common.target (Common.all m) x.log)

theorem found {x : Trace m} {i : Wide.Slot q} (yes : target q x = some i) : Needed x i :=
  (Common.target_iff ..).mp (List.find?_some yes)

theorem target_eq {x v : Trace m} (h : Steady q x v) : target q x = target q v := by
  have same : Common.target (Common.all m) x.log = (Common.target (Common.all m) v.log :
      Wide.Slot q → Bool) := by
    funext i
    exact Bool.eq_iff_iff.mpr ((Common.target_iff ..).trans
      ((h.needed i).trans (Common.target_iff ..).symm))
  rw [target,target,same]

def locate (q : Nat) (x : Trace m) : Tick (Option (Wide.Slot q)) :=
  let r := Select.Meter.first (fun i : Wide.Slot q ↦
    let ask := someOf x.log ((unrestricted m).address i)
    let up := someOf x.log fun a ↦ ⟨Screen.updateAt (i.val+1) a,3⟩
    ⟨ask.value && up.value,ask.steps+up.steps+2⟩) (List.finRange (q+1))
  ⟨r.value,r.steps+3*(q+1)+1⟩

theorem locate_value (q : Nat) (x : Trace m) : (locate q x).value = target q x := by
  simp only [locate,first_value,some_value,AccessCode.address_value,target]
  rfl

def locateCost (q : Nat) :=
  scanBound (q+1) (scanBound (q+1) (1+5)+scanBound (q+1) 3+2) + 3*(q+1) + 1

theorem locate_steps (x : Trace m) (len : x.log.length ≤ q+1) :
    (locate q x).steps ≤ locateCost q := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add_right _ (3*(q+1))
  apply first_steps List.length_finRange.le
  intro i _
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add
  · exact someOf_steps len fun y _ ↦
      (unrestricted m).address_steps i AccessCode.unrestricted_within y
  · exact someOf_steps len fun _ _ ↦ le_rfl

def index {n : Nat} : Option (Fin n) → Fin (n+1)
  | none => 0
  | some i => i.succ

def targetRow (m q : Nat) : Grouping m q (q+2) where
  pos := Nat.succ_pos _
  group x := index (target q x)
  run x :=
    let r := locate q x
    ⟨index r.value,r.steps+2⟩
  correct _ := by simp only [locate_value]
  stable _ _ e := congrArg index (target_eq e)

theorem targetRow_within (m q : Nat) : (targetRow m q).Within (locateCost q+2) :=
  fun x len _ ↦ Nat.add_le_add_right (locate_steps x len) 2

theorem locate_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ locateCost (q z)) :=
  let rows := pq.add (PolyBound.const 1)
  let one := ((scan_poly rows (PolyBound.const (1+5))).add
    (scan_poly rows (PolyBound.const 3))).add (PolyBound.const 2)
  ((scan_poly rows one).add ((PolyBound.const 3).mul rows)).add (PolyBound.const 1)

end Group

end Proofs.BeeKEM.Security.Live.Phase.Learning.Teach.Meter
