module

public import Proofs.BeeKEMVariants.D1.Paths.Traverse

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster Recover

variable {P S W A : Type} {M Q n i j k : ℕ} {q : Fin Q}
  {a : Variants.C1.Event (Fin M)} (tr : Trace Q M P S W A)

def Linked (n i : ℕ) :=
  let d := tr.base n
  ∀ k ∈ parents (d.book i).n,
    ∃ j ∈ d.state.hist.dag.atEvent i, ∃ b : Fin Q, b.val < n ∧
      lookup tr.flags j = some b ∧
      D1Path.label ((d.book i).nodes k) = .inr (parent M b k) ∧
      (messages tr n j).lookup (M-k) = some (tr.packetAt (parent M b k))

theorem carry (mem : i ∈ (tr.idx q).state.hist.seen) (old : Linked tr q.val i) :
    Linked tr (q.val+1) i := by
  have book : (tr.base (q.val+1)).book i = (tr.idx q).book i := by
    rw [tr.ending,Trace.after]
    cases pub : (tr.idx q).event (tr.cmd q) with
    | none => rw [(Stage.Index.pass q pub).2.1]
    | some a =>
      rw [(Stage.Index.send q pub).2,Function.update_of_ne ((tr.idx q).state.hist.before mem).ne]
  have ext := (tr.log_inc q).hist
  have sub := (tr.idx q).state.hist.dag.event_subset (tr.idx q).state.hist.closed mem
  dsimp only [Linked] at old ⊢
  rw [← tr.old] at old
  rw [book,ext.atEvent mem]
  intro k hi
  obtain ⟨j,hj,b,lt,born,label,packet⟩ := old k hi
  exact ⟨j,hj,b,lt.trans (Nat.lt_succ_self _),born,label,by rw [messages_keep tr q sub hj,packet]⟩

theorem newly (pub : tr.Posted q a) (dirty : k ∈ (tr.frame q).dirty) :
    D1Path.label ((tr.frame q).nodes k) = .inr (parent M q k) := by
  have ok := (D1Reset.OnTrace.actual tr tr.anchor pub).output
  have hit := (ok.written (i := k) ((tr.frame q).nodes k)).mpr ⟨dirty,rfl⟩
  rw [(ok.stored _ _ hit).2]
  rfl

theorem inserted (pub : tr.Posted q a)
    (old : ∀ u ∈ (tr.idx q).state.hist.seen, Linked tr q.val u) :
    Linked tr (q.val+1) (tr.idx q).state.hist.rank := by
  have hit : (tr.idx q).event (tr.cmd q) = some a := pub
  have newPacket : messages tr (q.val+1) (tr.idx q).state.hist.rank = tr.patch q := by
    simp [messages_step,hit]
  have hist : (tr.base (q.val+1)).state.hist = (tr.idx q).state.hist.publish a := by
    rw [tr.ending,Trace.after,(Stage.Index.send q hit).1]
  have book : (tr.base (q.val+1)).book (tr.idx q).state.hist.rank = tr.frame q := by
    rw [tr.ending,Trace.after,(Stage.Index.send q hit).2,Function.update_self]
    rfl
  dsimp only [Linked]
  rw [book,hist]
  intro k hi
  by_cases fresh : k ∈ (tr.frame q).dirty
  · refine ⟨_,Finset.mem_insert_self ..,q,Nat.lt_succ_self _,tr.birth pub,newly tr pub fresh,?_⟩
    rw [newPacket,patch_parent tr pub hi,ite_eq_left fresh]
  obtain ⟨u,hu,same,inside,eq⟩ := clean_frame tr hit hi fresh
  have prev := old u hu
  dsimp only [Linked] at prev
  rw [← tr.old] at prev
  obtain ⟨j,hj,b,lt,born,label,packet⟩ := prev k inside
  have past : j ∈ (tr.idx q).state.hist.inbox a.author := same.symm ▸ hj
  refine ⟨j,?_,b,lt.trans (Nat.lt_succ_self _),born,by rw [eq,label],?_⟩
  · apply Finset.mem_insert_of_mem
    rw [History.publish_past]
    exact past
  rw [messages_keep tr q ((tr.idx q).state.hist.sub a.author) past,packet]

theorem linked (n : ℕ) (le : n ≤ Q) :
    ∀ i ∈ (tr.base n).state.hist.seen, Linked tr n i := by
  induction n with
  | zero =>
    rw [Trace.base,tr.start]
    exact fun i h ↦ False.elim (Finset.notMem_empty i h)
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    have prev : ∀ i ∈ (tr.idx b).state.hist.seen, Linked tr b.val i := by
      rw [tr.old]
      exact ih b.isLt.le
    intro i hi
    change Linked tr (b.val+1) i
    rw [show n+1 = b.val+1 from rfl,tr.ending,Trace.after] at hi
    cases pub : (tr.idx b).event (tr.cmd b) with
    | none =>
      rw [(Stage.Index.pass b pub).1] at hi
      exact carry (q := b) (i := i) tr hi (prev i hi)
    | some a =>
      rw [(Stage.Index.send b pub).1] at hi
      rcases Finset.mem_insert.mp hi with rfl | old
      · exact inserted (q := b) (a := a) tr pub prev
      exact carry (q := b) (i := i) tr old (prev i old)

end BeeKEMVariants.Dynamic.D1Traverse
