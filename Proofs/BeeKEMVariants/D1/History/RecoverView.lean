module

public import Proofs.BeeKEMVariants.D1.History.RecoverIndex

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Recover

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Stage

variable {Q M i j : ℕ} {α β γ : Type} {x : Fin M}
    {d : Stage.Public Q M α γ} {w : Stage.Snapshot M α β γ} {held : Stage.Held β}

def entryAt (w : Stage.Snapshot M α β γ) (i : ℕ) :=
  w.history.find? fun e ↦ e.id == i

theorem entry_eq (held : Stage.Held β) (got : i ∈ d.idx.state.hist.inbox x) :
    entryAt (d.snapshot x held) i = some (d.fetch i) := by
  let xs := (d.idx.state.hist.inbox x).sort (· ≤ ·)
  let p := fun e : Stage.Entry M α γ ↦ e.id == i
  change List.find? p (xs.map d.fetch) = _
  cases hit : List.find? p (xs.map d.fetch) with
  | none =>
    have inside : d.fetch i ∈ xs.map d.fetch := List.mem_map.mpr
      ⟨i,(Finset.mem_sort _).mpr got,rfl⟩
    have bad := List.find?_eq_none.mp hit _ inside
    exact False.elim (bad (by simp [p,Stage.Public.fetch]))
  | some e =>
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp (List.mem_of_find?_eq_some hit)
    have he : a = i := beq_iff_eq.mp (List.find?_some (p := p) hit)
    rw [he]

def atMessages (w : Stage.Snapshot M α β γ) (i : ℕ) :=
  ((entryAt w i).map Stage.Entry.patch).getD []

def atEvent (w : Stage.Snapshot M α β γ) (x : Fin M) (i : ℕ) :=
  ((entryAt w i).map Stage.Entry.event).getD (.join x)

def atPast (w : Stage.Snapshot M α β γ) (i : ℕ) :=
  if i ∈ w.seen then ((entryAt w i).map Stage.Entry.past).getD ∅ else ∅

theorem messages_eq (held : Stage.Held β) (got : i ∈ d.idx.state.hist.inbox x) :
    atMessages (d.snapshot x held) i = d.messages i := by
  rw [atMessages,entry_eq held got]
  rfl

theorem event_eq (held : Stage.Held β) (got : i ∈ d.idx.state.hist.inbox x) :
    atEvent (d.snapshot x held) x i = d.idx.state.hist.event i := by
  rw [atEvent,entry_eq held got]
  rfl

theorem past_eq (held : Stage.Held β) (got : i ∈ d.idx.state.hist.inbox x) :
    atPast (d.snapshot x held) i = d.idx.state.hist.dag.past i := by
  rw [atPast,ite_eq_left (show i ∈ (d.snapshot x held).seen from got),entry_eq held got]
  rfl

theorem past_seen (mem : j ∈ atPast w i) : i ∈ w.seen := by
  unfold atPast at mem
  split at mem
  · assumption
  exact False.elim (Finset.notMem_empty _ mem)

structure Coherent (w : Stage.Snapshot M α β γ) (x : Fin M) : Prop where
  ranked : ∀ {i j}, i ∈ atPast w j → i < j
  trans : ∀ {i j}, i ∈ atPast w j → atPast w i ⊆ atPast w j
  closed : ∀ i ∈ w.seen, atPast w i ⊆ w.seen
  positive : ∀ i ∈ w.seen, 0 < i
  ordered : ∀ i ∈ w.seen, ∀ j ∈ w.seen, i < j →
    (atEvent w x i).author = (atEvent w x j).author → i ∈ atPast w j

theorem snapshot_coherent (d : Stage.Public Q M α γ) (x : Fin M) (held : Stage.Held β) :
    Coherent (d.snapshot x held) x := by
  let g := d.idx.state.hist
  constructor
  · intro i j m
    rw [past_eq held (show j ∈ g.inbox x from past_seen m)] at m
    exact g.dag.ranked m
  · intro i j m
    have hj : j ∈ g.inbox x := past_seen m
    rw [past_eq held hj] at m ⊢
    rw [past_eq held (g.localClosed x j hj m)]
    exact g.dag.trans m
  · intro i hi
    rw [past_eq held (show i ∈ g.inbox x from hi)]
    exact g.localClosed x i hi
  · exact fun i hi ↦ g.positive _ (g.sub x hi)
  intro i hi j hj lt eq
  change i ∈ g.inbox x at hi
  change j ∈ g.inbox x at hj
  rw [event_eq held hi,event_eq held hj] at eq
  rw [past_eq held hj]
  exact g.localOrdered _ _ hi _ hj lt eq

def graph (ok : Coherent w x) : DAG :=
  ⟨atPast w,ok.ranked,ok.trans⟩

def known (w : Stage.Snapshot M α β γ) (x y : Fin M) :=
  if y = x then w.seen else
    (w.seen.filter fun i ↦ (atEvent w x i).author = y).biUnion fun i ↦ insert i (atPast w i)

theorem known_sub (ok : Coherent w x) (y : Fin M) : known w x y ⊆ w.seen := by
  unfold known
  split
  · exact Finset.Subset.refl _
  intro j hj
  obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hj
  exact (graph ok).event_subset ok.closed (Finset.mem_filter.mp hi).1 mem

theorem known_closed (ok : Coherent w x) (y : Fin M) : (graph ok).Closed (known w x y) := by
  unfold known
  split
  · exact ok.closed
  intro j hj u hu
  obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hj
  exact Finset.mem_biUnion.mpr ⟨i,hi,(graph ok).event_closed i j mem hu⟩

def localHistory (ok : Coherent w x) : Variants.C1.History (Fin M) where
  seen := w.seen
  dag := graph ok
  event := atEvent w x
  inbox := known w x
  closed := ok.closed
  sub := known_sub ok
  localClosed := known_closed ok
  positive := ok.positive
  mine i hi := by
    unfold known
    split
    · exact hi
    exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_filter.mpr ⟨hi,rfl⟩,Finset.mem_insert_self ..⟩
  ordered := ok.ordered

theorem local_extends (d : Stage.Public Q M α γ) (x : Fin M) (held : Stage.Held β) :
    (localHistory (snapshot_coherent d x held)).Extends d.idx.state.hist := by
  let g := d.idx.state.hist
  refine ⟨g.sub x,?_,fun _ hi ↦ (past_eq held hi).symm,fun _ hi ↦ (event_eq held hi).symm⟩
  intro y
  change known (d.snapshot x held) x y ⊆ g.inbox y
  unfold known
  split
  · rename_i eq
    rw [eq]
    exact Finset.Subset.refl _
  intro j hj
  obtain ⟨i,hi,mem⟩ := Finset.mem_biUnion.mp hj
  obtain ⟨inside,author⟩ := Finset.mem_filter.mp hi
  change i ∈ g.inbox x at inside
  rw [event_eq held inside] at author
  rw [past_eq held inside] at mem
  have got : i ∈ g.inbox y := author ▸ (g.mine _ (g.sub x inside))
  exact g.dag.event_subset (g.localClosed y) got mem

open IdealSecret PPT

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {z : ℕ}

def encodeHeld (encode : β → Word) (xs : Stage.Held β) : List (ℕ × Word) :=
  xs.map fun e ↦ (e.1, (e.2.map encode).getD [])

def resume (C : Local) (W : Wire P) (z : ℕ) (encode : β → Word)
    (snap : Stage.Snapshot M (P z).PK β (Bits (bits z))) (x : Fin M)
    (valid : Coherent snap x) (i : ℕ) :=
  let g := localHistory valid
  D1Recovery.read C z g.dag g.event snap.seen i x (position g i)
    (slice W z M (latestPacket (atMessages snap) (g.dag.atEvent i))) (encodeHeld encode snap.held)

theorem resume_eq (C : Local) (W : Wire P) (z : ℕ) (encode : β → Word)
    (d : Stage.Public Q M (P z).PK (Bits (bits z))) (x : Fin M)
    (held : Stage.Held β) (i : ℕ) :
    resume C W z encode (d.snapshot x held) x (snapshot_coherent d x held) i =
      let g := d.idx.state.hist
      D1Recovery.read C z g.dag g.event (g.inbox x) i x (position g i)
        (slice W z M (latestPacket d.messages (g.dag.atEvent i))) (encodeHeld encode held) := by
  let g := d.idx.state.hist
  let l := localHistory (snapshot_coherent d x held)
  have ext : l.Extends g := local_extends d x held
  dsimp only [resume]
  change D1Recovery.read C z l.dag l.event (g.inbox x) i x (position l i)
    (slice W z M (latestPacket (atMessages (d.snapshot x held)) (l.dag.atEvent i)))
    (encodeHeld encode held) =
    D1Recovery.read C z g.dag g.event (g.inbox x) i x (position g i)
    (slice W z M (latestPacket d.messages (g.dag.atEvent i))) (encodeHeld encode held)
  by_cases got : i ∈ g.inbox x
  · have hi : i ∈ l.seen := got
    have inside : l.dag.atEvent i ⊆ l.seen := l.dag.event_subset l.closed hi
    have patches : latestPacket (atMessages (d.snapshot x held)) (l.dag.atEvent i) =
        latestPacket d.messages (l.dag.atEvent i) :=
      latestPacket_congr (fun _ h ↦ messages_eq held (inside h))
    have sub : g.inbox x ∩ l.dag.atEvent i ⊆ l.seen := Finset.inter_subset_left
    dsimp only [D1Recovery.read,position]
    simp only [patches,layout_stable ext hi,ext.atEvent hi,ext.event _ hi,
      latest,ext.rows_eq sub]
  simp only [D1Recovery.read,got,false_and,ite_false]

open Birth
variable {A : Type} {n : ℕ} {q : Fin Q}

section Held
variable (tr : Trace Q M α β γ A)

def heldAt (n : ℕ) (x : Fin M) : Stage.Held β :=
  let c := tr.base n
  (D1Recovery.ids c.state.hist x tr.k).map fun j ↦
    (j,(lookup c.sent j).map fun b ↦ (tr.lane (member M b)).1.pair.2)

private theorem member_before {a b : Fin Q} (M : ℕ) (lt : a < b) :
    member M a ≤ session M b := by
  have le (q : Fin Q) : member M q ≤ session M q := by
    simp [member,session,Fin.le_def,slot_val]
  exact (le a).trans ((Birth.next M lt).le.trans (le b))

theorem expose_held (expose : (tr.idx q).plan (tr.cmd q) = .expose x) :
    contents tr.k (tr.idx q) q (tr.cmd q) (tr.keys q) = heldAt tr q.val x := by
  simp only [contents, exposeList, expose, heldAt, ← tr.old]
  apply List.map_congr_left
  intro j kept
  obtain ⟨b,lt,_,now⟩ := (tr.certified q).old
    ((tr.idx q).state.hist.sub x (D1Recovery.id_row kept).1)
  have before := member_before M (show b < q from lt)
  simp [memberOf,now,Trace.keys,Controller.available,tr.roles,before]

theorem held_some (le : n ≤ Q) (inside : (i,none) ∈ heldAt tr n x) : False := by
  obtain ⟨j,hj,e⟩ := List.mem_map.mp inside
  obtain ⟨b,_,_,now⟩ := (tr.sound n le).old
    ((tr.base n).state.hist.sub x (D1Recovery.id_row hj).1)
  simp [now] at e

end Held

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {S : Setup P bits} {m t r : ℕ → ℕ} (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

theorem held_store (ordinary : tr.lane = lane S z X) (le : n ≤ Q) (x : Fin M) (q : Fin Q) :
    encodeHeld (message S z) (heldAt tr n x) =
      D1Recovery.store (tr.base n).state.hist x tr.k
        (D1Recovery.leafWords (tag Q M) p.program z (tapes S z tr.flags q q X)) := by
  rw [D1Recovery.store_eq]
  simp only [encodeHeld,heldAt,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro j hj
  obtain ⟨b,_,born,now⟩ := (tr.sound n le).old
    ((tr.base n).state.hist.sub x (D1Recovery.id_row hj).1)
  rw [now,D1Recovery.leafWords,Open.pair_eq p.good.keys,ordinary]
  simp only [tapes,project_tag M q born]
  rfl

end BeeKEMVariants.Dynamic.Recover
end
