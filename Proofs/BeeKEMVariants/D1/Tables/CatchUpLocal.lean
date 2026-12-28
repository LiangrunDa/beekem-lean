module

public import Proofs.BeeKEMVariants.D1.Tables.CatchUpRun

@[expose] public section

namespace BeeKEMVariants.Dynamic.CatchUp
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s t : View}
    {x : Fin M} {idx : Range.Index} {is : List Nat}

def moveItem (f : Nat → Nat) (a : Item M) : Item M := {a with slot := f a.slot}

def moveSource (f : Nat → Nat) (z : Source M) : Source M := {z with addr := f ∘ z.addr}

def moveFinish (f : Nat → Nat) (out : Finish M) : Finish M :=
  {out with source := moveSource f out.source, slots := out.slots.map f}

theorem move_source (f : Nat → Nat) (x : Fin M) (z : Source M) (a : Item M) :
    (moveSource f z).move x (moveItem f a) = moveSource f (z.move x a) := by
  have re : rekey (f ∘ z.addr) (moveItem f a) = f ∘ rekey z.addr a := by
    funext y
    by_cases h : a.event.row = some y <;> simp [rekey,moveItem,h]
  rw [move_eq,move_eq]
  simp only [moveSource,re]
  rfl

theorem move_replay (f : Nat → Nat) (x : Fin M) (m : Marks M) (z : Source M)
    (as : List (Item M)) :
    let p := replay x m z as
    replay x m (moveSource f z) (as.map (moveItem f)) = {p with source := moveSource f p.source} := by
  induction as generalizing z with
  | nil => rfl
  | cons a as ih =>
    rw [List.map_cons,replay,replay,move_source,ih]
    rfl

theorem move_emit (f : Nat → Nat) (addr : Fin M → Nat) (xs : List (Key M)) :
    emit (f ∘ addr) xs = ((emit addr xs).1.map f,(emit addr xs).2) := by
  rw [emit_spec,emit_spec,HotRoster.read,HotRoster.read,List.map_map]
  rfl

theorem move_run (f : Nat → Nat) (x : Fin M) (m : Marks M) (z : Source M)
    (old : Fin M → Option Nat) (xs : List (Key M)) (as : List (Item M)) :
    run x m (moveSource f z) old xs (as.map (moveItem f)) = moveFinish f (run x m z old xs as) := by
  simp only [run,move_replay]
  simp only [moveSource,combine,move_emit,moveFinish]

theorem delivery_local {state : Ledger.State (Fin M)} {r : Request (Fin M)}
    (rep : Range.Index.Represents state.hist.dag state.hist.event (state.hist.inbox x) idx)
    (hit : Ledger.plan state r = .receive x i) (m : Marks M)
    (top : Boundary.Topo state.hist.dag
      ((state.hist.inbox x ∪ state.hist.dag.atEvent i) \ state.hist.inbox x) is) (f : Nat → Nat) :
    let g := state.hist
    let s := g.inbox x
    let h := (Ledger.step state r).hist
    let t := h.inbox x
    let z := moveSource f (Source.load g s idx x)
    let as := (packets g is).map (moveItem f)
    let out := run x m z (binding g s) (rows g s) as
    out.keys = rows h t ∧ out.slots = (Stage.listAt h t).map f ∧
      out.frames ≤ budget (Roster.roster h t).card (t \ s).card := by
  dsimp only
  rw [move_run]
  have eq := delivery rep hit m top
  exact ⟨eq.keys,congrArg (List.map f) eq.slots,eq.charge⟩

theorem single_budget (n : Nat) : budget n 1 = 4*n + 826 := by
  unfold budget
  rw [show Nat.log2 1 = 0 by decide]

end BeeKEMVariants.Dynamic.CatchUp
