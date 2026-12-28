module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsTable
public import Proofs.BeeKEM.Security.CommonPackFeatureRenewCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Work

open Cost (Tick scanBound)
open Common.Pack.Meter (Routine)

def observe (m q : Nat) : Feature.Program (feature m q) where
  run i xs :=
    let tail := Feature.splitLast xs
    ⟨sender i tail.value.2,tail.steps+9⟩
  value i xs := by simp only [Feature.splitLast_value, feature]

def inspect (a : Fin (width m q r)) (test : Page m q → Bool) (l : Fin r) : Tick Bool :=
  ⟨test (lookup a l),l.val+40⟩

def run (a : Fin (width m q r)) (test : Page m q → Bool) : Tick Bool :=
  let z := Cost.every (List.finRange r) (inspect a test)
  ⟨z.value,z.steps+3*r+9⟩

theorem run_value (a : Fin (width m q r)) (test : Page m q → Bool) :
    (run a test).value = (List.finRange r).all (fun l ↦ test (lookup a l)) := by
  apply Bool.eq_iff_iff.mpr
  simp only [run,Cost.every_true,List.all_eq_true,inspect]

def price (q r : Nat) := scanBound r (r+40)+3*r+9+6 + (5*(q+1)+11)

theorem run_steps (a : Fin (width m q r)) (test : Page m q → Bool) :
    (run a test).steps ≤ scanBound r (r+40)+3*r+9 :=
  Nat.add_le_add_right (Nat.add_le_add_right
    (Cost.every_steps List.length_finRange.le (fun l _ ↦ Nat.add_le_add_right l.isLt.le 40)) _) _

def read (a : Fin (width m q r)) (i : Wide.Slot q) (xs : List (Query (User m))) : Tick Bool :=
  match Feature.unpack (m+2) xs with
  | none => ⟨false,6⟩
  | some y =>
    let z := run a (fun p ↦ decide (y = tag p.1.1 → p.2.1.val ≤ i.val+1 → i.val+1 ≤ p.2.2.val → False))
    ⟨z.value,z.steps+6⟩

theorem read_value (a : Fin (width m q r)) (i : Wide.Slot q) (xs : List (Query (User m))) :
    (read a i xs).value = (raw m q r).read a i xs := by
  simp only [read,raw,Feature.encode]
  cases Feature.unpack (m+2) xs with
  | none => rfl
  | some y => exact run_value _ _

def runRaw (m q r : Nat) : Routine (raw m q r) where
  initial a x := run a (fun p ↦ decide (p.1.1 = x → p.1.2 = 0))
  read := read
  initial_value _ _ := run_value _ _
  read_value := read_value

theorem raw_steps (m q r : Nat) : (runRaw m q r).Within (price q r) := by
  constructor
  · intro a x
    exact (run_steps _ _).trans ((Nat.le_add_right _ 6).trans (Nat.le_add_right ..))
  intro a i xs _ _
  change (read a i xs).steps ≤ price q r
  rw [read]
  split
  · change 6 ≤ price q r
    unfold price
    omega
  · exact (Nat.add_le_add_right (run_steps _ _) 6).trans (Nat.le_add_right ..)

theorem observe_steps (m q r : Nat) : (observe m q).Within (price q r) := by
  intro i xs len _
  change (Feature.splitLast xs).steps+9 ≤ price q r
  have := Feature.splitLast_steps xs
  unfold price
  omega

def routine (m q r : Nat) : Routine (table m q r) :=
  Guard.routine (runRaw m q r) (observe m q)

theorem fast (m q r : Nat) : (routine m q r).Within (Guard.price m q (price q r)) :=
  Guard.within _ _ (raw_steps m q r) (observe_steps m q r)

theorem price_poly {q r : Nat → Nat} (pq : PolyBound q) (pr : PolyBound r) :
    PolyBound (fun z ↦ price (q z) (r z)) :=
  let code := Cost.scan_poly pr (pr.add (PolyBound.const 40))
  let count := (PolyBound.const 3).mul pr
  let last := ((PolyBound.const 5).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 11)
  (((code.add count).add (PolyBound.const 9)).add (PolyBound.const 6)).add last

end Work

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
