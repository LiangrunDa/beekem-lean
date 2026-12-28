module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseAccept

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

variable {p tr}

theorem Arrival.wallet_same (arr : Arrival tr u i x) (R : Retention) :
    D1Correct.hold tr.lane (tr.step (u.val+1)).value.app.data x R =
    D1Correct.hold tr.lane (tr.step u.val).value.app.data x R := by
  have base (l : ℕ) : (tr.step l).value.app.data.idx = tr.base l := rfl
  simp only [D1Correct.hold,base]
  have eq : rows (tr.base (u.val+1)).state.hist.event
      ((tr.base (u.val+1)).state.hist.inbox x) x =
      rows (tr.base u.val).state.hist.event ((tr.base u.val).state.hist.inbox x) x := by
    rw [arr.next,← tr.old]
    exact (tr.idx u).state.hist.receive_rows x i x
  rw [eq]
  apply List.map_congr_left
  intro j mem
  have slot : j ∈ rows (tr.base u.val).state.hist.event
      ((tr.base u.val).state.hist.inbox x) x := by
    cases R with
    | all => exact (Finset.mem_sort _).mp mem
    | last k => exact (Finset.mem_sort _).mp (List.mem_of_mem_take mem)
  have seen := (tr.base u.val).state.hist.sub x (Finset.mem_filter.mp slot).1
  obtain ⟨b,_,born,before⟩ := (tr.sound _ u.isLt.le).old seen
  have same : j ∈ (tr.base (u.val+1)).state.hist.seen := by
    rw [arr.next,tr.old]
    exact seen
  obtain ⟨c,_,born',after⟩ := (tr.sound _ u.isLt).old same
  rw [after,before,Option.some.inj (born'.symm.trans born)]

theorem Arrival.receive (arr : Arrival tr u i x)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (old : Covers h.cache tr.flags (Recover.messages tr u.val) ((tr.idx u).state.hist.inbox x))
    (valid : h.valid)
    (ok : Ready p tr h.cache (u.val+1) i arr.seen x j b q v)
    (resident : wallet j = WalletAt S z tr.lane (tr.step u.val).value.app.data x (.last k) j) :
    let out := h.receive (z := z) p.program W i q (Recover.messages tr u.val i) wallet
      (D1Reset.OnTrace.history tr x u.val i).header
    out.1.valid ∧ Covers out.1.cache tr.flags (Recover.messages tr (u.val+1))
      ((tr.base (u.val+1)).state.hist.inbox x) ∧
      Answer v q out.2 k (u.val+1) i x tr p ∧
      out.2.map Run.value = Recover.actual p z k tr.lane (tr.step (u.val+1)).value.app.data i x := by
  have kept : wallet j =
      WalletAt S z tr.lane (tr.step (u.val+1)).value.app.data x (.last k) j := by
    rw [WalletAt,arr.wallet_same]
    exact resident
  obtain ⟨vld,_,answer⟩ := ok.physical valid kept
  rw [arr.same,arr.roots] at vld answer
  refine ⟨vld,?_,answer,answer.received arr.accepted⟩
  rw [arr.hot past,arr.same]
  dsimp only [Arrays.receive]
  rw [(Arrays.loadOne_ok valid (bounded ok.registered.birth).2 q _).2]
  exact old.add ok.registered.birth

end BeeKEMVariants.Dynamic.D1Traverse
