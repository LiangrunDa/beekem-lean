module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryCost
public import Proofs.BeeKEMVariants.D1.Tables.HistoryVisible

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

variable {P : Type} {D : Source V P} {G : Graph V} {done : V → Bool}
  {root : V} {z : Result V}

def meter (z : Result V) (wire : V → Nat) (items : Nat) :=
  z.probes + (z.probes-1) + z.first.length + z.order.length +
  (z.first.length + z.order.length) + (z.first.length + z.first.length) +
  z.order.length + items + z.reserve.length + z.transfer.length + volume wire z.transfer

def bill (E N h F T bytes : Nat) := 1 + 2*E + 7*N + h + F + T + bytes

variable [DecidableEq V]

theorem Exact.meter (h : Exact D G done root z) (wire : V → Nat) (n : Nat) :
    HistoryPull.meter z wire n =
      bill (edges G z.order) z.order.length n z.reserve.length z.transfer.length
        (volume wire (z.order.filter D.need)) := by
  unfold HistoryPull.meter bill
  rw [h.probes,h.once.length_eq,(h.wire wire).1]
  omega

theorem Exact.disjoint {Q : Type} {D' : Source V Q} {G' : Graph V} {root' : V} {z' : Result V}
    (a : Exact D G done root z) (b : Exact D' G' z.done root' z') :
    z.order.Disjoint z'.order ∧ z.transfer.Disjoint z'.transfer ∧ z.reserve.Disjoint z'.reserve := by
  have out : z.order.Disjoint z'.order := by
    intro v hv hv'
    exact Bool.noConfusion ((b.schedule.fresh hv').symm.trans ((a.schedule.done _).mpr (.inr hv)))
  exact ⟨out,fun v hv hv' ↦ out ((a.transfer_iff v).mp hv).1 ((b.transfer_iff v).mp hv').1,
    fun v hv hv' ↦ out ((a.reserve_iff v).mp hv).1 ((b.reserve_iff v).mp hv').1⟩

namespace Named
open Head.LocalName
variable {U Sig : Type} {st : Ledger.State U} {cert : U → Head.Archive U Sig}
  {hs : List (Head.Decode.Header U)} {sign : Head.Sign U Sig}
  {i : Nat} [DecidableEq U] {D : Directory U Sig} {done : Ptr U → Bool}

theorem Verified.cost (ok : Verified sign st hs cert D)
    {s : View} (old : Processed ok.atlas done s) (known : i ∈ st.hist.seen)
    (available : ∃ p, D.load (.inl (address st i)) = some p) (wire : Ptr U → Nat) :
    let root : Ptr U := Sum.inl (address st i)
    let z := ok.run done root
    let h := (st.hist.dag.atEvent i \ s).card
    let e := edges ok.graph z.order
    let a := (notes z).length
    let bytes := volume wire z.transfer
    meter z wire (messages z).length =
        bill e (h+a) h z.reserve.length z.transfer.length bytes ∧
      meter z wire (messages z).length ≤ 1 + 2*e + 9*(h+a) + h + bytes ∧
      prior ok.graph done root z + again ok.graph done root z + (h+a) = 1 + e := by
  obtain ⟨real,total⟩ := ok.lengths old known available
  have h := ok.exact_run done (.inl (address st i))
  have b := h.meter wire (messages (ok.run done (.inl (address st i)))).length
  rw [real,total,← (h.wire wire).1] at b
  dsimp only
  rw [real,b]
  obtain ⟨_,reserve,transfer⟩ := h.visits
  refine ⟨rfl,?_,?_⟩
  · unfold bill
    omega
  rw [← total,← h.calls.2,h.probes]

end Named
end BeeKEMVariants.Dynamic.HistoryPull
