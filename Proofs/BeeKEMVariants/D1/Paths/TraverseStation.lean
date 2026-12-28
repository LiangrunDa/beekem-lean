module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseRename

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ}
open Address

def Arrays.accept (h : Arrays Q M (P z).PK (Bits (bits z))) (C : Local) (W : Wire P)
    (id : Fin Q) (xs : Patch (P z).PK (Bits (bits z))) (wallet : ℕ → Option Word)
    (hdr : D1Reset.Header Q M) :=
  h.receive (z := z) C W id.val id xs wallet hdr

noncomputable section
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {cache : Cache Q M (P z).PK (Bits (bits z))}
  {wallet : ℕ → Option Word}
  {h : Arrays Q M (P z).PK (Bits (bits z))} {u : Fin Q}
  {e : ℕ → Fin Q} {hdr : D1Reset.Header Q M}

variable {p tr} {mem : i ∈ (tr.base n).state.hist.seen}

theorem Ready.local_read
    (ok : Ready p tr cache n i mem x j b q v)
    (le : n ≤ Q)
    (same : Address.Same tr.flags e (D1Reset.OnTrace.history tr x n i).header hdr)
    (all : Covers (Address.project tr.flags e h.cache) tr.flags (Recover.messages tr n)
      ((tr.base n).state.hist.dag.atEvent i))
    (resident : wallet (e j).val = WalletAt S z tr.lane (tr.step n).value.app.data x (.last k) j) :
    Answer v q (h.read (z := z) p.program W (e i).val wallet hdr) k n i x tr p := by
  rw [Address.read_local same]
  have agree := aligned tr W le mem ok.row all
  have key : (fun l ↦ wallet (e l).val) j =
      WalletAt S z tr.lane (tr.step n).value.app.data x (.last k) j := resident
  have hwin := D1Traverse.window (wallet := fun j ↦ wallet (e j).val) ok.result ok.located agree key
  exact ⟨hwin.1,hwin.2,actual_eq (wallet := fun j ↦ wallet (e j).val) ok.result ok.row ok.located agree key⟩

theorem Arrival.station (arr : Arrival tr u i x)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (unique : Address.Distinct e (insert i ((tr.idx u).state.hist.inbox x)))
    (old : Covers (Address.project tr.flags e h.cache) tr.flags (Recover.messages tr u.val)
      ((tr.idx u).state.hist.inbox x))
    (valid : h.valid)
    (ok : Ready p tr cache (u.val+1) i arr.seen x j b q v)
    (same : Address.Same tr.flags e (D1Reset.OnTrace.history tr x u.val i).header hdr)
    (resident : wallet (e j).val = WalletAt S z tr.lane (tr.step u.val).value.app.data
      x (.last k) j) :
    let out := h.accept (z := z) p.program W (e i) (Recover.messages tr u.val i) wallet hdr
    out.1.valid ∧ Covers (Address.project tr.flags e out.1.cache) tr.flags
      (Recover.messages tr (u.val+1)) ((tr.base (u.val+1)).state.hist.inbox x) ∧
      Answer v q out.2 k (u.val+1) i x tr p ∧
      out.2.map Run.value = Recover.actual p z k tr.lane (tr.step (u.val+1)).value.app.data i x := by
  let next := h.loadOne (e i).val (e i) (Recover.messages tr u.val i)
  obtain ⟨vld,eq⟩ := Arrays.loadOne_ok valid (e i).isLt.le (e i) (Recover.messages tr u.val i)
  have covers : Covers (Address.project tr.flags e next.cache) tr.flags
      (Recover.messages tr (u.val+1)) ((tr.base (u.val+1)).state.hist.inbox x) := by
    unfold next
    rw [eq,arr.same,arr.hot past]
    exact Address.add old unique
  have kept : wallet (e j).val =
      WalletAt S z tr.lane (tr.step (u.val+1)).value.app.data x (.last k) j := by
    rw [WalletAt,arr.wallet_same]
    exact resident
  have header : Address.Same tr.flags e (D1Reset.OnTrace.history tr x (u.val+1) i).header hdr :=
    arr.roots.symm ▸ same
  have scope := (tr.base (u.val+1)).state.hist.localClosed x
  have cover := covers.mono ((tr.base (u.val+1)).state.hist.dag.event_subset scope arr.accepted)
  have answer := ok.local_read (h := next) u.isLt header cover kept
  exact ⟨vld,covers,answer,answer.received arr.accepted⟩

end
end BeeKEMVariants.Dynamic.D1Traverse
