module

public import Proofs.BeeKEMVariants.D1.History.CorrectAgree
public import Proofs.BeeKEMVariants.D1.Stage.Message

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Correct

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Stage Birth Roster Recover

variable {Q M i j n z k : ℕ} {A α β γ : Type} {x u : Fin M} {q : Fin Q}
  {g h : Variants.C1.History (Fin M)} {s : View} {c : Stage.Index Q M}
  {a : Variants.C1.Event (Fin M)}

def changeKey (prior : Fin M → Option ℕ) (i : ℕ) :
    Variants.C1.Event (Fin M) → Fin M → Option ℕ
  | .join u | .update u => fun x ↦ if x = u then some i else prior x
  | .remove _ u => fun x ↦ if x = u then none else prior x
  | .grant .. => prior

def editKind (prior : Fin M → Option ℕ) (v : Stage.Version 1 M) :
    Variants.C1.Event (Fin M) → Change
  | .join _ => .grow
  | .grant .. => .keep
  | .update u => .replace (Stage.find v ((prior u).getD 0))
  | .remove _ u => (prior u).elim .keep fun j ↦ .shrink (Stage.find v j)

def next (before : State M) (i : ℕ) (a : Variants.C1.Event (Fin M)) (xs : List ℕ) : State M :=
  let v := match before.tree with
    | none => ⟨xs.length,Roster.rebuild (tag 1 M) (names M 0) xs,Heap.parents xs.length⟩
    | some t => Stage.edit 0 i t (editKind before.key t a)
  ⟨insert i before.seen,changeKey before.key i a,some i,some v,sessionId i a⟩

theorem publish_key {r : Security.Request (Fin M)} {creator : Fin M}
    (ok : Permit g creator r a) :
    address (g.publish a) (post g a) =
      changeKey (address g (g.inbox a.author)) g.rank a := by
  funext x
  cases r with
  | add y u =>
    obtain rfl := (Policy.grant_iff.mp ok).2.2.2
    exact address_grant g y u x
  | remove y u =>
    obtain rfl := (Policy.remove_iff.mp ok).2.2.2
    exact address_remove g y u x
  | update u =>
    have row := Policy.update_row ok
    cases a with
    | join v =>
      obtain rfl : v = u := Option.some.inj row
      exact address_join g _ x
    | update v =>
      obtain rfl : v = u := Option.some.inj row
      exact address_update ok x
    | _ => contradiction
  | _ => contradiction

theorem historical_next {r : Security.Request (Fin M)} {creator : Fin M}
    (ok : Permit g creator r a) (ext : (g.publish a).Extends h) :
    historical h g.rank =
      next (materialize h (h.dag.past g.rank)) g.rank (h.event g.rank)
        (listAt h (h.dag.atEvent g.rank)) := by
  have mem : g.rank ∈ (g.publish a).seen := Finset.mem_insert_self ..
  have old := (g.publish_extends a).trans ext
  have key : address h (h.dag.atEvent g.rank) =
      changeKey (address h (h.dag.past g.rank)) g.rank (h.event g.rank) := by
    rw [ext.atEvent mem,ext.past _ mem,ext.event _ mem, g.publish_past, g.publish_event,
      show address h ((g.publish a).dag.atEvent g.rank) = address (g.publish a) (post g a)
        from funext (address_stable ext
          ((g.publish a).dag.event_subset (g.publish a).closed mem)),
      show address h (g.inbox a.author) = address g (g.inbox a.author)
        from funext (address_stable old (g.sub _)), publish_key ok]
  rw [event_state,key]
  have kind (v : Stage.Version 1 M) :
      editKind (address h (h.dag.past g.rank)) v (h.event g.rank) =
        Recover.change h (h.dag.past g.rank) v (h.event g.rank) := by
    cases h.event g.rank <;> rfl
  dsimp only [next,materialize]
  conv_lhs => rw [layout]
  cases prior : priorVersion h (h.dag.past g.rank) with
  | none => rfl
  | some j => simp only [Option.map_some,kind];rfl

theorem event_membership (g : Variants.C1.History (Fin M)) (i : ℕ) (x : Fin M) :
    (historical g i).Member x ↔
      ((materialize g (g.dag.past i)).Member x ∨ g.event i = .join x) ∧
        ¬ ∃ y, g.event i = .remove y x := by
  rw [historical,member_iff,member_iff]
  cases h : g.event i with
  | grant a y => simp [active_grant h]
  | _ =>
    have structural : (g.event i).structural := by rw [h];rfl
    rw [active_event structural,h]

def Published (π : Controller.Primitive α β γ) (d : Controller.Lane (Q*(M+1)) α β γ)
    (w : Stage.Public Q M α γ) (i : ℕ) : Prop :=
  let h := w.idx.state.hist
  let a := h.event i
  ∃ (q : Fin Q) (before : Stage.Index Q M) (r : Security.Request (Fin M)) (creator : Fin M),
    lookup w.idx.sent i = some q ∧ before.state.hist.rank = i ∧
    before.state.owner = some creator ∧ before.plan (.inr r) = .publish a ∧
    Permit before.state.hist creator r a ∧ (∀ x, a.row = some x ↔ r = .update x) ∧
    (before.state.hist.publish a).Extends h ∧ h.dag.past i = before.state.hist.inbox a.author ∧
    w.idx.book i = before.work q (.inr r) ∧
    w.messages i = Stage.message π d before q (.inr r)

structure EventLaw (π : Controller.Primitive α β γ) (d : Controller.Lane (Q*(M+1)) α β γ)
    (w : Stage.Public Q M α γ) (i : ℕ) : Prop where
  origin : Published π d w i
  change :
    let g := w.idx.state.hist
    historical g i = next (materialize g (g.dag.past i)) i (g.event i)
      (listAt g (g.dag.atEvent i))
  output :
    let g := w.idx.state.hist
    (historical g i).output = sessionId i (g.event i)
  membership :
    let g := w.idx.state.hist
    ∀ x, (historical g i).Member x ↔
      ((materialize g (g.dag.past i)).Member x ∨ g.event i = .join x) ∧
        ¬ ∃ y, g.event i = .remove y x
  author :
    let g := w.idx.state.hist
    (historical g i).Member (g.event i).author

theorem published (run : Trace Q M α β γ A) (le : n ≤ Q)
    (mem : i ∈ (run.base n).state.hist.seen) :
    Published run.π run.lane (run.step n).value.app.data i := by
  obtain ⟨b,_,birth,lookup⟩ := (run.sound n le).old mem
  obtain ⟨q,lt,pub,rank,book,patch,_⟩ := from_history run b n le i mem
  have found := run.birth pub
  rw [rank,birth] at found
  obtain rfl := Option.some.inj found
  obtain ⟨req,_,cmd,_⟩ := Stage.Index.origin pub
  have plan := Stage.Index.event_iff.mp pub
  rw [cmd] at plan
  obtain ⟨creator,owner,permit⟩ := Ledger.publish_origin plan
  have ext := later_history run pub lt le
  refine ⟨_,_,req,creator,lookup,rank,owner,plan,permit,
    fun _ ↦ Policy.publish_row_iff permit,ext,?_,?_,?_⟩
  · refine (congrArg (run.base n).state.hist.dag.past rank.symm).trans ?_
    exact (ext.past _ (Finset.mem_insert_self ..)).trans (History.publish_past _ _)
  · exact book.trans (by rw [Trace.frame,cmd])
  exact patch.trans ((run.message_eq _).trans (by rw [cmd]))

theorem event_of_published {π : Controller.Primitive α β γ}
    {d : Controller.Lane (Q*(M+1)) α β γ} {w : Stage.Public Q M α γ}
    (pub : Published π d w i) : EventLaw π d w i := by
  have witness := pub
  obtain ⟨_,_,_,_,_,rank,_,_,permit,_,ext,_⟩ := witness
  refine ⟨pub,?_,congrArg State.output (event_state _ _),event_membership _ _,?_⟩
  · have eq := historical_next permit ext
    rw [rank] at eq
    exact eq
  have act := (ext.active_event (Finset.mem_insert_self ..)).mpr (Roster.author_active permit)
  rw [rank] at act
  exact member_iff.mpr act

theorem event (run : Trace Q M α β γ A) (le : n ≤ Q)
    (mem : i ∈ (run.base n).state.hist.seen) :
    EventLaw run.π run.lane (run.step n).value.app.data i :=
  event_of_published (published run le mem)

end BeeKEMVariants.Dynamic.D1Correct
end
