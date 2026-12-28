module

public import Proofs.BeeKEM.Security.PhaseRepeatedRowsSeries
public import Proofs.BeeKEM.Security.CommonPackCostSlice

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

open Cost (Tick)
open Common.Pack.Meter (Routine)

def inspect : Bool → List (Query (User m)) → Tick Bool
  | p, [] => ⟨p,1⟩
  | _, y :: ys =>
    let z := inspect (flag y) ys
    ⟨z.value,z.steps + 4⟩

theorem inspect_value (p : Bool) (qs : List (Query (User m))) :
    (inspect p qs).value = monitor p qs := by
  induction qs generalizing p with
  | nil => rfl
  | cons y ys ih => exact ih (flag y)

theorem inspect_steps (p : Bool) (qs : List (Query (User m))) :
    (inspect p qs).steps = 4 * qs.length + 1 := by
  induction qs generalizing p with
  | nil => rfl
  | cons y ys ih =>
    simp only [inspect,List.length_cons,ih]
    omega

def routine (m q cut : Nat) : Routine (program m q cut) where
  initial _ _ := ⟨true,1⟩
  read _ j qs :=
    if j.val+1 ≤ cut then ⟨true,4⟩
    else
      let active := inspect false qs
      ⟨active.value,active.steps + 4⟩
  initial_value _ _ := rfl
  read_value _ j qs := by
    by_cases yes : j.val+1 ≤ cut <;> simp [yes,program,choose,inspect_value]

def price (q : Nat) := 4 * (q+1) + 5

theorem within (m q cut : Nat) : (routine m q cut).Within (price q) := by
  constructor
  · intro i u
    exact Nat.le_add_left _ _ |>.trans' (by decide : 1 ≤ 5)
  · intro i j qs size _
    simp only [routine,price]
    split <;> simp only [inspect_steps] <;> omega

theorem price_poly {q : Nat → Nat} (pq : PolyBound q) : PolyBound (fun z ↦ price (q z)) :=
  ((PolyBound.const 4).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 5)

def timed (m q l : Nat → Nat) (z k : Nat) : Routine (series m q l z k) :=
  routine (m z) (q z) (l z+5)

theorem timed_fast {m q l : Nat → Nat} (pq : PolyBound q) :
    ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → (timed m q l z k).Within (p z) :=
  ⟨_,price_poly pq,fun _ _ _ ↦ within _ _ _⟩

end Rows
end Cycles
end Proofs.BeeKEM.Security.Live.Phase
