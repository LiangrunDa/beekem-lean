module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryPointer

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

namespace Named
open Head.LocalName
variable {U Sig : Type} {st : Ledger.State U} {cert : U → Head.Archive U Sig}
  {hs : List (Head.Decode.Header U)} {sign : Head.Sign U Sig}
  {v w : Ptr U} {i : Nat}

variable [DecidableEq U] {D : Directory U Sig}

def rank (D : Directory U Sig) (st : Ledger.State U)
    (cert : U → Head.Archive U Sig) (v : Ptr U) :=
  ((meaning D st cert v).card,tier v)

theorem Verified.smaller (ok : Verified sign st hs cert D)
    (edge : w ∈ D.refs Packet.refs v) :
    Prod.Lex Nat.lt Nat.lt (rank D st cert w) (rank D st cert v) := by
  have sub : meaning D st cert w ⊆ gather (meaning D st cert) (D.refs Packet.refs v) :=
    fun _ mem ↦ mem_gather.mpr ⟨w,edge,mem⟩
  have h := ok.shape v
  unfold Shape at h
  cases eq : label D st v with
  | none =>
    rw [eq] at h
    have incl : meaning D st cert w ⊆ meaning D st cert v := by rw [h.1]; exact sub
    exact Prod.Lex.right' Nat.lt (Finset.card_le_card incl) (h.2 _ edge)
  | some i =>
    rw [eq] at h
    refine Prod.Lex.left _ _ ?_
    rw [h.2] at sub
    rw [h.1,DAG.atEvent,Finset.card_insert_of_notMem (st.hist.dag.not_past _)]
    exact Nat.lt_succ_of_le (Finset.card_le_card sub)

theorem Verified.wf (ok : Verified sign st hs cert D) :
    WellFounded (fun u v ↦ u ∈ D.refs Packet.refs v) := by
  apply Subrelation.wf (r := InvImage (Prod.Lex Nat.lt Nat.lt) (rank D st cert))
    (fun {_ _} h ↦ ok.smaller h)
  exact InvImage.wf (rank D st cert) (Prod.lex Nat.lt_wfRel Nat.lt_wfRel).wf

def Verified.graph (ok : Verified sign st hs cert D) : Graph (Ptr U) :=
  ⟨D.refs Packet.refs, ok.wf⟩

def Verified.atlas (ok : Verified sign st hs cert D) : Atlas st.hist.dag ok.graph where
  label := label D st
  span := meaning D st cert
  injective left right := (tag_at ok.publicData.valid left).2.trans
    (tag_at ok.publicData.valid right).2.symm
  real := by
    intro v i hit
    have shape := ok.shape v
    rw [Shape,hit] at shape
    exact shape
  aux := by
    intro v off
    have shape := ok.shape v
    rw [Shape,off] at shape
    exact shape.1

theorem Verified.label_at (ok : Verified sign st hs cert D)
    (known : i ∈ st.hist.seen) (available : ∃ p, D.load (.inl (address st i)) = some p) :
    ok.atlas.label (.inl (address st i)) = some i := by
  obtain ⟨p,hit⟩ := available
  change label D st _ = _
  rw [label,hit]
  exact number_at ok.publicData.valid known

def Verified.run (ok : Verified sign st hs cert D) (done : Ptr U → Bool) (root : Ptr U) :=
  pull D Packet.refs ok.wf done root

theorem Verified.exact_run (ok : Verified sign st hs cert D)
    (done : Ptr U → Bool) (root : Ptr U) :
    Exact D ok.graph done root (ok.run done root) :=
  pull_exact D Packet.refs ok.wf done root

theorem Verified.local_order (ok : Verified sign st hs cert D)
    {s : View} {done : Ptr U → Bool} (old : Processed ok.atlas done s)
    (known : i ∈ st.hist.seen) (available : ∃ p, D.load (.inl (address st i)) = some p) :
    let z := ok.run done (.inl (address st i))
    let ids := z.order.filterMap (label D st)
    Boundary.Topo st.hist.dag (st.hist.dag.atEvent i \ s) ids ∧
      Processed ok.atlas z.done (s ∪ st.hist.dag.atEvent i) := by
  have res := (ok.exact_run done (.inl (address st i))).topological old
  rw [(ok.atlas.real (ok.label_at known available)).1] at res
  exact res

end Named
end BeeKEMVariants.Dynamic.HistoryPull
