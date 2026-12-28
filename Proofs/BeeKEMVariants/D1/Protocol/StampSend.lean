module

public import Proofs.BeeKEMVariants.D1.Protocol.Stamp

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Stamp

open Security
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage

variable {Q M : ℕ} {P S W A : Type} (tr : Trace Q M P S W A)
    {q b : Fin Q} {a x : Fin M} {r : Request (Fin M)} {e : Event (Fin M)}
    {i j n : ℕ}

variable {U : Type}

def outgoing (seq own : ℕ) (p : Permit.Packet U) (d : Permit.Change U) : Fields U :=
  let op : D1Wire.Meta.Operation U := match p.event with
    | .grant _ y => .grant y p.label.1 p.label.2.1 p.label.2.2
    | .join _ => .join d.counts.drops own
    | .update _ => .update
    | .remove _ y => .remove y
  ⟨(p.event.author,seq+1),op,p.width⟩

def prepare [DecidableEq U] (r : Request U) (width : ℕ) (args : List Permit.Row) :
    Option (Event U × Permit.Packet U × Permit.Change U) :=
  match Permit.evaluate r args, args with
  | some e, [me,dest] => some (e,Permit.send e width me dest)
  | some e, [me] => some (e,Permit.send e width me me)
  | _,_ => none

def publish [DecidableEq U] (r : Request U) (seq own width : ℕ) (args : List Permit.Row) :
    Option (Fields U × Permit.Change U) :=
  (prepare r width args).map fun v ↦ (outgoing seq own v.2.1 v.2.2, v.2.2)

theorem prepare_eq [DecidableEq U] (r : Request U) (width : ℕ)
    (db : U → U → Permit.Row) :
    prepare r width ((Permit.reads r).map fun p ↦ db p.1 p.2) = Permit.dispatch r width db := rfl

def own (q : Fin Q) (a : Fin M) :=
  let g := (tr.idx q).state.hist
  Threshold.tau g.dag g.event (g.inbox a) a

theorem send_fields (q : Fin Q) (e : Event (Fin M)) :
    let author := e.author
    let res := Permit.send e (Home.cache tr q.val author).tally.size
      (Home.rows tr q author author) (Home.rows tr q author (Permit.subject e))
    outgoing ((tr.idx q).state.count author) (own tr q author) res.1 res.2 =
      fields tr q e := by
  have good := (Home.atRound tr q).fits e.author
  dsimp only [Home.rows, Permit.expected, Permit.row]
  rw [good.tally]
  cases e <;> simp only [outgoing, Permit.send, Permit.totals, Permit.subject, Event.author,
    Policy.invited, Permit.bump, Permit.stamp, drops, fields, D1Wire.Meta.operation,
    own, Home.address]
  rfl

def fromRows (db : U → U → Permit.Row) (r : Request U) :=
  (Permit.reads r).map fun p ↦ db p.1 p.2

theorem fromRows_length (db : U → U → Permit.Row) (r : Request U) :
    (fromRows db r).length ≤ 2 := by
  rw [fromRows,List.length_map]
  exact Permit.reads_le _

theorem sent (cmd : tr.cmd q = .inr r) (pub : tr.Posted q e) :
    let a := e.author
    ∃ d, publish r ((tr.idx q).state.count a) (own tr q a)
        (Home.cache tr q.val a).tally.size (fromRows (Home.rows tr q) r) =
          some (fields tr q e,d) ∧
       Home.cache tr (q.val+1) = Function.update (Home.cache tr q.val) a
          (Permit.write (Home.cache tr q.val a) d) := by
  have hit := Index.event_iff.mp pub
  have read : Home.Read tr q r (Home.rows tr q) := fun _ _ ↦ rfl
  have allow := (Home.permit_at tr cmd read).mp hit
  obtain ⟨d,eq,write⟩ := Home.dispatch_at tr cmd hit read
  dsimp only
  refine ⟨d,?_,write⟩
  rw [publish,fromRows,prepare_eq,Permit.dispatch_eq,allow,Option.map_some,Option.map_some]
  rw [Permit.dispatch_eq,allow,Option.map_some] at eq
  have done := congrArg (fun p ↦ p.2.2) (Option.some.inj eq)
  exact congrArg₂ (fun f c ↦ some (f,c)) (send_fields tr q e) done

def targets (r : Request U) := (Permit.reads r).map Prod.snd

def who : Request U → Option U
  | .update y | .add y _ | .remove y _ => some y
  | _ => none

theorem points {y : U} (r : Request U) (h : who r = some y) (db : U → U → Permit.Row) :
    (targets r).map (db y) = fromRows db r := by
  cases r <;> simp only [who,Option.some.injEq] at h <;>
    first | contradiction | subst y; rfl

theorem local_author (cmd : tr.cmd q = .inr r) (pub : tr.Posted q e) :
    who r = some e.author := by
  have h := Index.event_iff.mp pub
  rw [cmd,Index.plan] at h
  obtain ⟨_,_,perm⟩ := Ledger.publish_origin h
  have row := (Permit.publish_reads perm).1
  cases r <;> simp only [Permit.reads,List.mem_cons,List.not_mem_nil,Prod.mk.injEq,
    or_false,who,Option.some.injEq] at row ⊢ <;> grind

theorem publish_iff (cmd : tr.cmd q = .inr r) {y : Fin M} (h : who r = some y)
    (seq ownValue width : ℕ) :
    (publish r seq ownValue width ((targets r).map (Home.rows tr q y))).isSome = true ↔
      ∃ ev, tr.Posted q ev := by
  rw [points r h,publish,fromRows,prepare_eq,Permit.dispatch_eq,
    Option.isSome_map,Option.isSome_map,Option.isSome_iff_exists]
  apply exists_congr
  intro ev
  exact (Home.permit_at tr cmd (db := Home.rows tr q) (fun _ _ ↦ rfl)).symm.trans
    Index.event_iff.symm

def Sender (q : Fin Q) (r : Request (Fin M)) (f : Fields (Fin M)) : Prop :=
  let a := f.name.1
  tr.cmd q = .inr r ∧ who r = some a ∧ (targets r).length ≤ 2 ∧
    ∃ d, publish r ((tr.idx q).state.count a) (own tr q a)
        (Home.cache tr q.val a).tally.size ((targets r).map (Home.rows tr q a)) =
          some (f,d) ∧
       Home.cache tr (q.val+1) = Function.update (Home.cache tr q.val) a
          (Permit.write (Home.cache tr q.val a) d)

theorem sender (cmd : tr.cmd q = .inr r) (pub : tr.Posted q e) :
    Sender tr q r (fields tr q e) := by
  have author := local_author tr cmd pub
  refine ⟨cmd,author,?_,?_⟩
  · rw [targets,List.length_map]
    exact Permit.reads_le _
  dsimp only [fields]
  rw [points r author]
  exact sent tr cmd pub

theorem published (pub : tr.Posted q e) :
    ∃ u, Sender tr q u (fields tr q e) := by
  obtain ⟨u,cmd,_⟩ := Home.actual_publish tr (Index.event_iff.mp pub)
  exact ⟨u,sender tr cmd pub⟩

end Proofs.BeeKEM.Variants.C1.Stamp
