module

public import Proofs.BeeKEMVariants.D1.Tables.RosterStep
public import Proofs.BeeKEMVariants.D1.Protocol.Ledger

@[expose] public section

namespace BeeKEMVariants.Dynamic.HotRoster
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Threshold

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s : View}
    {x : Fin M} {idx : Range.Index}

variable {t : View} {a : Item M} {e : Variants.C1.Event (Fin M)}
  {state : Ledger.State (Fin M)} {r : Request (Fin M)}

def advance (idx : Range.Index) (a : Item M) := idx.step a.event.structural a.past

structure Result (g : Variants.C1.History (Fin M)) (s : View) (idx : Range.Index)
    (a : Item M) (h : Variants.C1.History (Fin M)) (t : View) : Prop where
  keys : step idx (binding g s) (drops g s) (rows g s) a = rows h t
  addr : rekey (last g s) a = last h t
  count : recount (drops g s) a = drops h t
  index : Range.Index.Represents h.dag h.event t (advance idx a)

theorem Result.read_eq (result : Result g s idx a h t) :
    read (rekey (last g s) a) (step idx (binding g s) (drops g s) (rows g s) a) =
      Stage.listAt h t := by
  rw [result.keys,result.addr,read_rows]

theorem Result.charge (result : Result g s idx a h t) :
    let n := (Roster.roster h t).card
    (kept idx (rows g s) a).1.length ≤ n+1 ∧ (kept idx (rows g s) a).2 ≤ n+2 := by
  simpa only [result.keys,length_rows] using
    step_charge idx (binding g s) (drops g s) (rows g s) a

theorem arrival (rep : Range.Index.Represents g.dag g.event s idx) (sub : s ⊆ g.seen)
    (hc : g.dag.Closed s) (known : i ∈ g.seen) (hi : i ∉ s) (ready : g.dag.past i ⊆ s) :
    Result g s idx (incoming g i) g (insert i s) :=
  ⟨step_value rep hc hi ready,rekey_value sub hc known hi,recount_value hi,rep.step hc hi ready⟩

theorem drops_stable (ext : g.Extends h) (sub : s ⊆ g.seen) : drops h s = drops g s := by
  funext y
  rw [drops,drops,removals_stable ext sub]

theorem Result.before (result : Result h s idx a h t) (ext : g.Extends h) (sub : s ⊆ g.seen) :
    Result g s idx a h t := by
  obtain ⟨eq,addr,count,index⟩ := result
  rw [rows_stable ext sub,binding_stable ext sub,drops_stable ext sub] at eq
  rw [last_stable ext sub] at addr
  rw [drops_stable ext sub] at count
  exact ⟨eq,addr,count,index⟩

theorem sent (g : Variants.C1.History (Fin M)) (e : Variants.C1.Event (Fin M)) :
    incoming (g.publish e) g.rank = localItem g e := by
  have ext := g.publish_extends e
  have sub := g.sub e.author
  rw [incoming,History.publish_past,History.publish_event]
  simp only [localItem,item,size,ext.structure_eq sub,drops_stable ext sub,tau_stable ext sub]

theorem old_item (ext : g.Extends h) (known : i ∈ g.seen) : incoming h i = incoming g i := by
  have sub := g.closed i known
  simp only [incoming,item,ext.past i known,ext.event i known,size,ext.structure_eq sub,
    drops_stable ext sub,tau_stable ext sub]

theorem issue (rep : Range.Index.Represents g.dag g.event (g.inbox e.author) idx) :
    Result g (g.inbox e.author) idx (localItem g e) (g.publish e) (Roster.post g e) := by
  have ext := g.publish_extends e
  have sub := g.sub e.author
  have known : g.rank ∈ (g.publish e).seen := Finset.mem_insert_self ..
  have hi : g.rank ∉ g.inbox e.author := fun h ↦ g.fresh (sub h)
  have out := arrival (rep.stable ext sub) (sub.trans ext.seen)
    (ext.closed sub (g.localClosed _)) known hi (History.publish_past g e).le
  rw [sent] at out
  rw [Roster.post,DAG.atEvent,History.publish_past]
  exact out.before ext sub

theorem issue_local (rep : Range.Index.Represents g.dag g.event (g.inbox e.author) idx) :
    kept idx (rows g (g.inbox e.author)) (localItem g e) = (rows g (g.inbox e.author),0) := by
  simp [kept,cut,rep.count,localItem,item]

theorem issue_edit (rep : Range.Index.Represents g.dag g.event (g.inbox e.author) idx) :
    let s := g.inbox e.author
    (plan idx (binding g s) (drops g s) (localItem g e)).apply (rows g s) =
      rows (g.publish e) (Roster.post g e) := by
  simpa only [step,issue_local rep] using (issue rep).keys

theorem send (rep : Range.Index.Represents state.hist.dag state.hist.event
    (state.hist.inbox e.author) idx) (hit : Ledger.plan state r = .publish e) :
    Result state.hist (state.hist.inbox e.author) idx (localItem state.hist e)
      (Ledger.step state r).hist ((Ledger.step state r).hist.inbox e.author) := by
  have h : (Ledger.step state r).hist = state.hist.publish e := by
    change Ledger.nextHist state (Ledger.plan state r) = _
    rw [hit]
    rfl
  rw [h,← History.publish_slice]
  exact issue rep

theorem receive_view (known : i ∈ g.seen) (ready : g.dag.past i ⊆ g.inbox x) :
    (g.receive x i).inbox x = insert i (g.inbox x) := by
  rw [History.receive_inbox g x i known,DAG.atEvent]
  ext j
  simp only [Finset.mem_union,Finset.mem_insert]
  exact ⟨fun h ↦ h.elim .inr (Or.imp_right (fun m ↦ ready m)),
    fun h ↦ h.elim (fun eq ↦ .inr (.inl eq)) .inl⟩

theorem receive (rep : Range.Index.Represents g.dag g.event (g.inbox x) idx)
    (known : i ∈ g.seen) (hi : i ∉ g.inbox x) (ready : g.dag.past i ⊆ g.inbox x) :
    Result g (g.inbox x) idx (incoming g i) (g.receive x i) ((g.receive x i).inbox x) := by
  rw [receive_view known ready]
  obtain ⟨keys,addr,count,index⟩ := arrival rep (g.sub _) (g.localClosed _) known hi ready
  exact ⟨keys,addr,count,index⟩

theorem deliver (rep : Range.Index.Represents state.hist.dag state.hist.event
    (state.hist.inbox x) idx) (hit : Ledger.plan state r = .receive x i)
    (ready : state.hist.dag.past i ⊆ state.hist.inbox x) :
    Result state.hist (state.hist.inbox x) idx (incoming state.hist i)
      (Ledger.step state r).hist ((Ledger.step state r).hist.inbox x) := by
  obtain ⟨_,_,known,hi,eq,_⟩ := Ledger.receive_origin hit
  rw [eq]
  exact receive rep known hi ready

theorem grant (idx : Range.Index) (old : Fin M → Option Nat) (ds ls : Fin M → Nat)
    (xs : List (Key M)) (a : Item M) {y : Fin M} (eq : a.event = .grant x y) :
    step idx old ds xs a = xs ∧ kept idx xs a = (xs,0) ∧
      rekey ls a = ls ∧ recount ds a = ds ∧ advance idx a = idx := by
  simp [step,kept,cut,plan,Edit.apply,advance,Range.Index.step,eq,Event.structural]
  constructor
  · funext j
    simp [rekey,eq,Event.row]
  · funext j
    simp [recount,eq,Boundary.target]

end BeeKEMVariants.Dynamic.HotRoster
