module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedRefill

@[expose] public section

namespace BeeKEMVariants.Dynamic.Maintained
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i : Nat} {x y : Fin M} {g h : Variants.C1.History (Fin M)}
    {s t : View} {f : Nat → Nat} {e : Variants.C1.Event (Fin M)}

variable {z : Site M} {a : Item M} {is : List Nat}

open RosterTree.Fast

def shifted (f : Nat → Nat) (u : Restored M) : Restored M :=
  {u with data := CatchUp.moveFinish f u.data}

theorem move_mend (f : Nat → Nat) (z : Site M) (x : Fin M)
    (src : CatchUp.Source M) (bind : Fin M → Option Nat) (as : List (Item M)) :
    mend z.store.tree z.store.chain x z.marks (CatchUp.moveSource f src)
      bind (as.map (CatchUp.moveItem f)) =
    shifted f (mend z.store.tree z.store.chain x z.marks src bind as) := by
  simp only [mend,replayLive,CatchUp.move_replay]
  simp only [CatchUp.moveSource,blend,CatchUp.move_emit]
  rfl

def Site.fix (z : Site M) (x : Fin M) (as : List (Item M)) :=
  mend z.store.tree z.store.chain x z.marks z.source (D1Pool.read z.store.pool) as

def Site.batch (z : Site M) (x : Fin M) (as : List (Item M)) : Site M :=
  let u := z.fix x as
  ⟨refill z.store u,u.data.source,u.data.marks⟩

def batchFrames (z : Site M) (x : Fin M) (as : List (Item M)) :=
  let u := z.fix x as
  let queries := (CatchUp.replay x z.marks z.source as).buffer.pending.length
  u.frames + refillFrames u + 3*queries

def repair (n h : Nat) := mendBudget n h + (16*n + 4) + 3*h

theorem Good.bindings (ok : Good z g s x f) (as : List (Item M)) :
    let pending := (CatchUp.replay x z.marks z.source as).buffer.pending
    pending.length ≤ as.length ∧
      ∀ k ∈ pending, D1Pool.Runs (D1Pool.readCode (user k)) z.store.pool z.store.pool
        (binding g s (user k)) 3 0 :=
  ⟨(CatchUp.replay_spec x z.marks z.source as).2.1,fun _ _ ↦ ok.ready.pool.binding_cost _⟩

theorem Good.batch (ok : Good z g s x f) (chain : Chain g s is t) :
    let as := (packets g is).map (CatchUp.moveItem f)
    let u := z.fix x as
    let next := z.batch x as
    let n := (Roster.roster g t).card
    Good next g t x f ∧ next.capacity = max z.capacity n ∧
      u.data.slots = (Stage.listAt g t).map f ∧
      Refilled z.store u g t ∧ batchFrames z x as ≤ repair n is.length := by
  let as := (packets g is).map (CatchUp.moveItem f)
  let src := CatchUp.Source.load g s z.source.index x
  let u := mend z.store.tree z.store.chain x z.marks src (binding g s) (packets g is)
  have good : Installed z.store.tree g t x z.marks is.length u :=
    mend_spec ok.ready.chain x z.marks chain ok.index
  have same : z.fix x as = shifted f u := by
    rw [Site.fix,ok.source_eq,ok.ready.pool.same]
    exact move_mend f z x src _ _
  have out : Refilled z.store (z.fix x as) g t := by
    rw [same]
    exact ok.refill_ok good.linked good.tag good.data.keys
  let next := z.batch x as
  have cap : next.capacity = max z.capacity (Roster.roster g t).card := out.ready.capacity
  have data : next.source = CatchUp.moveSource f u.data.source := by
    rw [show next.source = (z.fix x as).data.source from rfl,same]
    rfl
  have valid : Good next g t x f := by
    refine ⟨by rw [cap]; exact out.ready,?_,?_,?_,?_⟩
    · rw [data]; exact good.data.index
    · rw [data]; exact good.data.count
    · rw [data,CatchUp.moveSource,good.data.addr]
    rw [data]; exact good.data.self
  refine ⟨valid,cap,?_,out,?_⟩
  · change (z.fix x as).data.slots = _
    rw [same]
    exact congrArg (List.map f) good.data.slots
  have probes := (ok.bindings as).1
  have bound : (z.fix x as).frames ≤ mendBudget (Roster.roster g t).card is.length :=
    by rw [same]; exact good.charge
  have size : as.length = is.length := by simp [as,packets]
  rw [size] at probes
  change batchFrames z x as ≤ _
  dsimp only [batchFrames,repair]
  rw [out.budget]
  exact Nat.add_le_add (Nat.add_le_add bound le_rfl) (Nat.mul_le_mul_left _ probes)

end BeeKEMVariants.Dynamic.Maintained
