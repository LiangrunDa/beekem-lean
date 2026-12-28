module

public import Proofs.BeeKEM.Security.PhaseRepeatedRecord
public import Proofs.BeeKEM.Security.CommonPackOnline

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

namespace Rows

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m d : Nat} {a b : User m} {xs : List (User m)}
    {i : Wide.Slot q} {s : View} {rs : List Nat}

def flag : Query (User m) → Bool
  | .compromise .. => true
  | _ => false

def monitor (p : Bool) (qs : List (Query (User m))) :=
  qs.foldl (fun _ x ↦ flag x) p

def choose (cut : Nat) (i : Wide.Slot q) (qs : List (Query (User m))) : Bool :=
  decide (i.val+1 ≤ cut) || monitor false qs

def program (m q cut : Nat) : Common.Pack.Online m q 1 where
  initial _ _ := true
  read _ := choose cut

def decision (i : Wide.Slot q) (p : Bool) (qs : List (Query (User m))) : Bool :=
  monitor p (beforeRow i qs)

theorem decision_cons (i : Wide.Slot q) (p : Bool) (y : Query (User m)) (ys : List (Query (User m))) :
    decision i p (y :: ys) = if endsAt i y then p else decision i (flag y) ys := by
  cases h : endsAt i y <;> simp only [decision,beforeRow,monitor,h,Bool.false_eq_true,
    ↓reduceIte,List.foldl_nil,List.foldl_cons]

theorem no_change {ys : List (Query (User m))}
    (ok : ∀ y ∈ ys, endsAt i y = false ∧ flag y = false) (rest : List (Query (User m))) :
    decision i false (ys ++ rest) = decision i false rest := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    obtain ⟨left,right⟩ := ok y List.mem_cons_self
    rw [List.cons_append,decision_cons,left,right]
    exact ih (fun z hz ↦ ok z (List.mem_cons_of_mem _ hz))

theorem skip_delivery (i : Wide.Slot q) (a : User m) (d : Nat) (xs : List (User m))
    (rest : List (Query (User m))) :
    decision i false (deliveries a d xs ++ rest) = decision i false rest := by
  apply no_change
  intro y mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨rfl,rfl⟩

theorem skip_setup (a b : User m) (xs : List (User m)) (lt : xs.length+3 < i.val+1)
    (rest : List (Query (User m))) :
    decision i false (setupLog a b xs ++ rest) = decision i false rest := by
  induction xs generalizing rest with
  | nil =>
    have a1 : 1 ≠ i.val+1 := by omega
    have a2 : 2 ≠ i.val+1 := by omega
    have a3 : 3 ≠ i.val+1 := by omega
    simp only [setupLog,beginLog,sentLog,addedLog,deliveries,List.map_cons,List.map_nil,
      List.cons_append,List.nil_append,decision_cons,flag,endsAt,a1,a2,a3,decide_false,
      Bool.false_eq_true,↓reduceIte]
  | cons y ys ih =>
    rw [setupLog,List.append_assoc,ih (by simp only [List.length_cons] at lt; omega)]
    have off : ys.length+4 ≠ i.val+1 := by simp only [List.length_cons] at lt; omega
    simp only [addedLog,List.cons_append,decision_cons,flag,endsAt,off,decide_false,
      Bool.false_eq_true,↓reduceIte,skip_delivery]

theorem skip_first (a b : User m) (xs : List (User m)) (lt : xs.length+5 < i.val+1)
    (rest : List (Query (User m))) :
    decision i false (firstLog a b xs ++ rest) = decision i false rest := by
  have first : xs.length+4 ≠ i.val+1 := by omega
  have second : xs.length+4+1 ≠ i.val+1 := by omega
  rw [firstLog,List.append_assoc,List.append_assoc,skip_setup _ _ _ (by omega)]
  simp only [pairLog,receipt,List.cons_append,List.nil_append,exchangeLog,List.append_assoc,
    decision_cons,flag,endsAt,first,second,decide_false,Bool.false_eq_true,↓reduceIte,skip_delivery]

theorem skip_turns (a : User m) (d r : Nat) (le : d ≤ i.val+1) (rest : List (Query (User m))) :
    decision i false (turns a d r ++ rest) =
      if d+r ≤ i.val+1 then decision i false rest else false := by
  induction r generalizing d with
  | zero => simp [turns,le]
  | succ r ih =>
    simp only [turns,List.cons_append,decision_cons,endsAt,flag]
    by_cases eq : d = i.val+1
    · simp only [decide_eq_true_eq,eq,show ¬ i.val+1+(r+1) ≤ i.val+1 by omega,↓reduceIte]
    · simp only [decide_eq_true_eq,eq,↓reduceIte,ih (d+1) (by omega),show d+1+r=d+(r+1) by omega]

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
