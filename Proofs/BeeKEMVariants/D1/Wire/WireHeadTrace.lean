module

public import Proofs.BeeKEMVariants.D1.Wire.WireHeadFrame
public import Proofs.BeeKEMVariants.D1.Transport.NameIndex

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Meta

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Roster Stage Heap

variable {Q M i j : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {α β γ A : Type}
    (tr : Trace Q M α β γ A)

def requests : ℕ → List (Request (Fin M))
  | 0 => []
  | n+1 =>
    requests n ++ if lt : n < Q then
      match tr.cmd ⟨n,lt⟩ with
      | .inl _ => []
      | .inr r => [r]
      else []

theorem requests_run (n : ℕ) (le : n ≤ Q) :
    Ledger.run (Ledger.init tr.anchor) (requests tr n) = (tr.base n).state := by
  induction n with
  | zero => rw [Trace.base,tr.start]; rfl
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    rw [requests,dite_eq_left (show n < Q from le),Ledger.run_append,ih (by omega)]
    change Ledger.run (tr.base q.val).state
      (match tr.cmd q with | .inl _ => [] | .inr r => [r]) = (tr.base (q.val+1)).state
    rw [← tr.old,tr.ending,Trace.after]
    cases tr.cmd q <;> rfl

def token (M : ℕ) : Head.Sign (Fin M) Unit := fun _ _ _ ↦ ()

def station (q : Fin Q) (x : Fin M) :=
  Head.Trace.endpoint (token M) x tr.anchor (requests tr q.val)

theorem tracked (q : Fin Q) (x : Fin M) :
    Head.Trace.Tracked (token M) x (tr.idx q).state (station tr q x)
      (Head.Trace.charges (Ledger.init tr.anchor) x (requests tr q.val)) := by
  rw [tr.old,← requests_run tr q.val q.isLt.le]
  exact Head.Trace.tracked _ _ _ _

def afterState (q : Fin Q) := (tr.base (q.val+1)).state

theorem posted_request (pub : tr.Posted q a) :
    ∃ r, Ledger.plan (tr.idx q).state r = .publish a ∧
      afterState tr q = Ledger.step (tr.idx q).state r := by
  obtain ⟨r,_,cmd,_⟩ := Stage.Index.origin pub
  have sent := Stage.Index.event_iff.mp pub
  rw [cmd] at sent
  refine ⟨r,sent,?_⟩
  rw [afterState,tr.ending,Trace.after,cmd]
  rfl

theorem history_eq (pub : tr.Posted q a) :
    (afterState tr q).hist = (tr.idx q).state.hist.publish a := by
  rw [afterState,tr.ending,Trace.after,(Stage.Index.send q pub).1]

def causal (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  let st := (tr.idx q).state
  let front := (station tr q a.author).top.wire
  Head.LocalName.header (Head.LocalName.address (afterState tr q))
    ⟨a.author,st.hist.rank,front⟩

theorem author_count (pub : tr.Posted q a) :
    (causal tr q a).name = (a.author,(tr.idx q).state.count a.author+1) := by
  obtain ⟨r,sent,eq⟩ := posted_request tr pub
  change Head.LocalName.address (afterState tr q) _ = _
  rw [eq]
  exact Head.LocalName.published_address sent (.refl _)

theorem prior_links (q : Fin Q) (a : Variants.C1.Event (Fin M)) :
    (causal tr q a).refs = Head.LocalName.links (Head.LocalName.address (tr.idx q).state)
      (station tr q a.author).top.wire := by
  apply List.map_congr_left
  intro l mem
  have safe := Head.Decode.wire_safe (tracked tr q a.author).valid l mem
  cases l with
  | note k => rfl
  | real j =>
    rw [Head.LocalName.link,Head.LocalName.link]
    exact congrArg Sum.inl (Head.LocalName.address_stable (tr.certified q).valid
      (tr.log_inc q) ((tr.idx q).state.hist.sub a.author safe))

def beforeCount (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  let h := (tr.idx q).state.hist
  (members h (h.inbox a.author)).card

def source (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  sourceVersion (tr.idx q).book (tr.idx q).state.hist a.author

theorem causal_budget (pub : tr.Posted q a) :
    let st := (tr.idx q).state
    let rs := (causal tr q a).refs
    (station tr q a.author).view st.hist = st.hist.inbox a.author ∧
      rs.length ≤ beforeCount tr q a + 2 ∧
      match source tr q a with
      | some u => rs.length = 1 ∧ rs.length + (tr.frame q).dirty.card ≤
          1 + 2 * Nat.clog 2 (max u.n (tr.frame q).n)
      | none => (tr.frame q).dirty.card = (tr.frame q).n-1 ∧
          rs.length + (tr.frame q).n + (tr.frame q).dirty.card ≤
            3 * max (beforeCount tr q a) (tr.frame q).n + 1 := by
  obtain ⟨_,sent,_⟩ := posted_request tr pub
  dsimp only [causal]
  rw [Head.LocalName.length_header]
  dsimp only [Trace.frame,Stage.Index.work]
  rw [show _ = some a from pub]
  exact Head.Trace.publication q (tracked tr q a.author) sent (tr.certified q).cat

def operation (h : Variants.C1.History (Fin M)) (a : Variants.C1.Event (Fin M)) :
    Operation (Fin M) :=
  let s := h.inbox a.author
  let removed := fun x ↦ (Threshold.removals h.event s x).card
  match a with
  | .join x => .join (removed x) (Threshold.tau h.dag h.event s x)
  | .update _ => .update
  | .grant y x => .grant x (Threshold.activations h.event s x).card (removed x) (removed y)
  | .remove _ x => .remove x

def Operation.event {U : Type} (x : U) : Operation U → Variants.C1.Event U
  | .join .. => .join x
  | .update => .update x
  | .grant y _ _ _ => .grant x y
  | .remove y => .remove x y

theorem operation_event (h : Variants.C1.History (Fin M)) (a : Variants.C1.Event (Fin M)) :
    (operation h a).event a.author = a := by cases a <;> rfl

def historyList (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  let h := (tr.idx q).state.hist
  listAt (h.publish a) (post h a)

def actionData (q : Fin Q) (a : Variants.C1.Event (Fin M)) : Edit (Fin M) :=
  match source tr q a with
  | none => .inr ((historyList tr q a).map (Head.LocalName.address (afterState tr q)))
  | some u => .inl (action (tr.idx q).state.hist u a)

theorem slots_length (pub : tr.Posted q a) :
    (historyList tr q a).length = (tr.frame q).n := by
  have eq := listAt_spec (g := (tr.idx q).state.hist.publish a) (post (tr.idx q).state.hist a)
  rw [historyList,← List.toFinset_card_of_nodup eq.1,eq.2]
  exact (tr.fit pub).count

theorem slot_address (pub : tr.Posted q a) (mem : j ∈ historyList tr q a) :
    let st := afterState tr q
    let name := Head.LocalName.address st j
    st.index name.1 name.2 = some j := by
  have present := List.mem_toFinset.mpr mem
  rw [historyList,(listAt_spec _).2] at present
  have sub := roster_sub _ _ present
  have inside : j ∈ (afterState tr q).hist.seen := by
    rw [history_eq tr pub]
    exact ((tr.idx q).state.hist.publish a).dag.event_subset
      ((tr.idx q).state.hist.publish a).closed (Finset.mem_insert_self ..) sub
  exact (Head.LocalName.address_iff (tr.sound (q.val+1) q.isLt).valid).mpr ⟨inside,rfl⟩

theorem slot_nodup (pub : tr.Posted q a) :
    ((historyList tr q a).map (Head.LocalName.address (afterState tr q))).Nodup := by
  apply (listAt_spec (g := (tr.idx q).state.hist.publish a) (post (tr.idx q).state.hist a)).1.map_on
  intro i hi j hj eq
  have l := slot_address tr pub hi
  have r := slot_address tr pub hj
  dsimp only at l r
  rw [eq] at l
  exact Option.some.inj (l.symm.trans r)

def dirtyFor {U : Type} (n : ℕ) : Edit U → Finset ℕ
  | .inl .keep => ∅
  | .inl .grow => addPath (n-1)
  | .inl (.replace v) => path v
  | .inl (.shrink v) => removePath (n+1) v
  | .inr _ => parents n

theorem dirty_eq (pub : tr.Posted q a) :
    dirtyFor (tr.frame q).n (actionData tr q a) = (tr.frame q).dirty := by
  have pos := tr.positive pub
  simp only [actionData,source,Trace.frame,Stage.Index.work,show _ = some a from pub,
    Stage.publish] at pos ⊢
  cases old : sourceVersion (tr.idx q).book (tr.idx q).state.hist a.author with
  | none => rfl
  | some u =>
    rw [old] at pos
    dsimp only at pos ⊢
    cases h : action (tr.idx q).state.hist u a with
    | keep | grow | replace => rfl
    | shrink v =>
      rw [h] at pos
      change 0 < u.n-1 at pos
      change removePath (u.n-1+1) v = removePath u.n v
      rw [show u.n-1+1=u.n by omega]

end BeeKEMVariants.Dynamic.D1Wire.Meta
