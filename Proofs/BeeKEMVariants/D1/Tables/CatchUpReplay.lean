module

public import Proofs.BeeKEMVariants.D1.Tables.CatchUpUnique
public import Proofs.BeeKEMVariants.D1.Index.Range

@[expose] public section

namespace BeeKEMVariants.Dynamic.CatchUp
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s t : View}
    {x : Fin M} {idx : Range.Index} {is : List Nat}

open Range.Program

structure Source (M : Nat) where
  index : Range.Index
  count : Fin M → Nat
  addr : Fin M → Nat
  self : Nat

def Source.load (g : Variants.C1.History (Fin M)) (s : View) (idx : Range.Index)
    (x : Fin M) : Source M :=
  ⟨idx,drops g s,last g s,Threshold.tau g.dag g.event s x⟩

def probeKey (idx : Range.Index) (ds : Fin M → Nat) (a : Item M) : Option (Key M) :=
  let yes := Expr.eval idx a.tag probe
  match a.event with
  | .join x =>
    if decide (ds a.event.author = a.count) && yes then some (key a.tag x) else none
  | _ => none

def Source.move (z : Source M) (x : Fin M) (a : Item M) : Source M :=
  let gone := match Boundary.target a.event with
    | none => z.count
    | some y => Function.update z.count y (z.count y+1)
  let next := match a.event.row with
    | none => z.addr
    | some y => Function.update z.addr y a.slot
  let tag := shift z.index a x z.self
  let out := applyEvent z.index a.event.structural a.past
  ⟨out,gone,next,tag⟩

theorem key_eq (idx : Range.Index) (ds : Fin M → Nat) (a : Item M) :
    probeKey idx ds a = propose idx ds a := by
  obtain ⟨e,j,p,u,t⟩ := a
  cases e <;> simp [probeKey,probe_eq,propose,accept]

theorem move_eq (z : Source M) (x : Fin M) (a : Item M) :
    z.move x a = ⟨advance z.index a,recount z.count a,rekey z.addr a,shift z.index a x z.self⟩ := by
  rw [recount_one,rekey_one]
  simp only [Source.move,advance,Range.Index.step,applyEvent,append_eq]
  cases Boundary.target a.event <;> cases a.event.row <;> rfl

theorem move_at (x : Fin M) (rep : Range.Index.Represents g.dag g.event s idx)
    (sub : s ⊆ g.seen) (hc : g.dag.Closed s)
    (known : i ∈ g.seen) (hi : i ∉ s) (ready : g.dag.past i ⊆ s) :
    (Source.load g s idx x).move x (incoming g i) =
      Source.load g (insert i s) (advance idx (incoming g i)) x := by
  simp only [move_eq,Source.load,recount_value hi,rekey_value sub hc known hi,shift_value rep hc hi ready]

structure Prepared (M : Nat) where
  source : Source M
  buffer : Buffer M
  frames : Nat

def replay (x : Fin M) (m : Marks M) (z : Source M) : List (Item M) → Prepared M
  | [] => ⟨z,start m z.index.n,1⟩
  | a::as =>
    let offered := probeKey z.index z.count a
    let charge := 2 + probe.steps z.index a.tag + eventSteps z.index a.event.structural a.past
    let rest := replay x m (z.move x a) as
    ⟨rest.source,rest.buffer.push a offered,charge + rest.frames⟩

theorem replay_spec (x : Fin M) (m : Marks M) (z : Source M) (as : List (Item M)) :
    let out := replay x m z as
    Models (prepare z.index z.count as) out.buffer ∧
      out.buffer.pending.length ≤ as.length ∧ out.buffer.gone.epoch = m.epoch + 1 ∧
      out.frames ≤ 803 * as.length + 1 := by
  induction as generalizing z with
  | nil => exact ⟨models_start _ _,le_rfl,rfl,le_rfl⟩
  | cons a as ih =>
    obtain ⟨model,len,epoch,charge⟩ := ih (z.move x a)
    simp only [replay,prepare,List.length_cons,Buffer.push_epoch,key_eq]
    refine ⟨?_,(Buffer.push_length ..).trans (Nat.succ_le_succ len),epoch,?_⟩
    · have eq : prepare (z.move x a).index (z.move x a).count as =
          prepare (advance z.index a) (recount z.count a) as := by rw [move_eq]
      rw [eq] at model
      exact model.push _ _
    have first := probe_cost z.index a.tag
    have second := event_cost z.index a.event.structural a.past
    omega

theorem replay_value (x : Fin M) (m : Marks M) (chain : Chain g s is t)
    (rep : Range.Index.Represents g.dag g.event s idx) :
    let as := packets g is
    (replay x m (Source.load g s idx x) as).source =
      Source.load g t (as.foldl advance idx) x := by
  induction chain generalizing idx with
  | done => rfl
  | next sub hc known hi ready _ ih =>
    simp only [packets,List.map_cons,List.foldl_cons,replay,move_at x rep sub hc known hi ready]
    exact ih (rep.step hc hi ready)

end BeeKEMVariants.Dynamic.CatchUp
