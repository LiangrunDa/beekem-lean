module

public import Proofs.BeeKEM.Security.PhaseTrafficFrontierSchedule
public import Proofs.BeeKEM.Security.CommonPackCostRules

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Frontier

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Work

open Cost (Tick scanBound)
open Common.Pack.Meter (Routine)

def replay (s : Syntax.State (User m)) : List (Query (User m)) → Tick (Syntax.State (User m))
  | [] => ⟨s,1⟩
  | a :: xs =>
    let next := if Learning.Journal.keep a then Learning.Journal.read s a else s
    let tail := replay next xs
    ⟨tail.value,tail.steps+15⟩

theorem replay_value (s : Syntax.State (User m)) (xs : List (Query (User m))) :
    (replay s xs).value = (Learning.Journal.key xs).foldl Learning.Journal.read s := by
  unfold Learning.Journal.key
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    rw [replay,List.filter_cons]
    cases Learning.Journal.keep a <;> exact ih _

theorem replay_steps (s : Syntax.State (User m)) (xs : List (Query (User m))) :
    (replay s xs).steps = 15 * xs.length + 1 := by
  induction xs generalizing s with
  | nil => rfl
  | cons _ _ ih =>
    simp only [replay,List.length_cons,ih]
    omega

def field (c : Table m q r) (u : User m) (e : Nat) (l : Fin r) : Tick Bool :=
  ⟨decide ((c.2 l).1 = u → e ≤ (c.2 l).2.val),l.val+20⟩

def entry (c : Table m q r) (v : View) : Query (User m) → Tick Bool
  | .update u l =>
    if 0 < l ∧ l ∈ v then
      let checked := Cost.every (List.finRange r) (field c u l)
      ⟨checked.value,checked.steps+r+8⟩
    else ⟨true,6⟩
  | _ => ⟨true,2⟩

theorem entry_value (c : Table m q r) (v : View) (a : Query (User m)) :
    (entry c v a).value = checkRow c v a := by
  cases a with
  | update u l =>
    by_cases yes : 0 < l ∧ l ∈ v
    · apply Bool.eq_iff_iff.mpr
      simp only [entry,checkRow,ite_eq_left yes,Cost.every_true,field,permitAt,List.all_eq_true]
    · simp only [entry,checkRow,ite_eq_right yes]
  | _ => rfl

def price (r : Nat) := scanBound r (r+20) + r + 8

theorem entry_steps (c : Table m q r) (v : View) (a : Query (User m)) :
    (entry c v a).steps ≤ price r := by
  have flat : 6 ≤ price r := by unfold price; omega
  cases a with
  | update u l =>
    rw [entry]
    split
    · refine Nat.add_le_add_right (Nat.add_le_add_right (Cost.every_steps ?_ ?_) _) _
      · exact List.length_finRange.le
      · intro i _
        exact Nat.add_le_add_right i.isLt.le 20
    · exact flat
  | _ => exact le_trans (by decide : 2 ≤ 6) flat

def run (idx : Fin (groups m q r)) (j : Wide.Slot q) (xs : List (Query (User m))) : Tick Bool :=
  let c := decode idx
  let s := replay none xs
  let marked := Cost.every xs (entry c ((Syntax.dag s.value).atEvent (j.val+1)))
  ⟨decide (j.val+1 ≤ c.1.val) && marked.value, s.steps+marked.steps+r+12⟩

theorem run_value (idx : Fin (groups m q r)) (j : Wide.Slot q) (xs : List (Query (User m))) :
    (run idx j xs).value = test (decode idx) j xs := by
  apply Bool.eq_iff_iff.mpr
  simp only [run,replay_value,test,Learning.Journal.decode,Bool.and_eq_true,
    Cost.every_true,List.all_eq_true,entry_value]

def charge (q r : Nat) := 15*(q+1)+1 + scanBound (q+1) (price r) + r + 12

theorem run_steps (idx : Fin (groups m q r)) (j : Wide.Slot q) (xs : List (Query (User m)))
    (len : xs.length ≤ q+1) : (run idx j xs).steps ≤ charge q r := by
  refine Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add ?_ ?_) _) _
  · rw [replay_steps]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 15 len) 1
  · exact Cost.every_steps len (fun _ _ ↦ entry_steps ..)

def routine (m q r : Nat) : Routine (program m q r) where
  initial idx _ := ⟨decide (0 < (decode idx).1.val),r+9⟩
  read := run
  initial_value _ _ := rfl
  read_value := run_value

theorem fast (m q r : Nat) : (routine m q r).Within (charge q r) := by
  constructor
  · intro idx u
    change r + 9 ≤ charge q r
    unfold charge
    omega
  · exact fun idx j xs len _ ↦ run_steps idx j xs len

theorem charge_poly {q : Nat → Nat} (pq : PolyBound q) (r : Nat) :
    PolyBound (fun z ↦ charge (q z) r) :=
  let len := pq.add (PolyBound.const 1)
  let scan := Cost.scan_poly len (PolyBound.const (price r))
  (((((PolyBound.const 15).mul len).add (PolyBound.const 1)).add scan).add
    (PolyBound.const r)).add (PolyBound.const 12)

end Work

end Frontier
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
