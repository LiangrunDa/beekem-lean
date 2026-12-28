module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseWarm
public import Proofs.BeeKEMVariants.D1.History.CorrectAgree

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {cache : Cache Q M (P z).PK (Bits (bits z))}
  {wallet : ℕ → Option Word}
  {h : Arrays Q M (P z).PK (Bits (bits z))} {u : Fin Q}

structure Arrival (u : Fin Q) (i : ℕ) (x : Fin M) : Prop where
  prior : i ∈ (tr.idx u).state.hist.seen
  missing : i ∉ (tr.idx u).state.hist.inbox x
  next : (tr.base (u.val+1)).state.hist = (tr.idx u).state.hist.receive x i
  seen : i ∈ (tr.base (u.val+1)).state.hist.seen
  accepted : i ∈ (tr.base (u.val+1)).state.hist.inbox x
  same : Recover.messages tr (u.val+1) = Recover.messages tr u.val
  roots : D1Reset.OnTrace.history tr x (u.val+1) = D1Reset.OnTrace.history tr x u.val

theorem arrival (hit : (tr.idx u).plan (tr.cmd u) = .receive x i) : Arrival tr u i x := by
  obtain ⟨_,seen,miss,eq⟩ := D1Correct.delivery u hit
  have next : (tr.base (u.val+1)).state.hist = (tr.idx u).state.hist.receive x i := by
    rw [tr.ending]
    exact eq
  have skip : (tr.idx u).event (tr.cmd u) = none := by rw [Stage.Index.event,hit]
  refine ⟨seen,miss,next,?_,?_,?_,?_⟩
  · rw [next]
    exact seen
  · rw [next]
    exact (tr.idx u).state.hist.receive_mem x i seen
  · rw [Recover.messages_step,skip]; rfl
  rw [D1Reset.OnTrace.history,dite_eq_left u.isLt]
  dsimp only
  rw [skip,D1Reset.next]

variable {tr}

theorem Arrival.hot (arr : Arrival tr u i x)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x) :
    (tr.base (u.val+1)).state.hist.inbox x = insert i ((tr.idx u).state.hist.inbox x) := by
  rw [arr.next,(tr.idx u).state.hist.receive_inbox x i arr.prior,DAG.atEvent,
    Finset.union_insert,Finset.union_eq_left.mpr past]

theorem Arrival.prepare (arr : Arrival tr u i x)
    (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (row : ((tr.idx u).state.hist.event i).row.isSome)
    (member : Active (tr.idx u).state.hist.dag (tr.idx u).state.hist.event
      ((tr.idx u).state.hist.dag.atEvent i) x)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (old : Covers h.cache tr.flags (Recover.messages tr u.val) ((tr.idx u).state.hist.inbox x)) :
    ∃ j b q v, Ready p tr h.cache (u.val+1) i arr.seen x j b q v := by
  apply prepared p tr ordinary honest u.isLt arr.seen
  · rw [arr.next]
    exact row
  · rw [arr.next]
    exact D1Correct.member_iff.mpr member
  rw [arr.next,arr.same]
  exact old.mono past

end BeeKEMVariants.Dynamic.D1Traverse
