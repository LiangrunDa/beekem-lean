module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryVisible
public import Proofs.BeeKEMVariants.D1.Tables.CatchUpLocal

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

namespace Named
open Head.LocalName HotRoster

variable {M i : Nat} {x : Fin M} {idx : Range.Index} {r : Request (Fin M)}
  {Sig : Type} {st : Ledger.State (Fin M)} {cert : Fin M → Head.Archive (Fin M) Sig}
  {hs : List (Head.Decode.Header (Fin M))} {sign : Head.Sign (Fin M) Sig}
  {D : Directory (Fin M) Sig} {done : Ptr (Fin M) → Bool}

def payload (table : Name (Fin M) → Item M) (z : Result (Ptr (Fin M))) :=
  (messages z).map table

theorem Verified.input (ok : Verified sign st hs cert D)
    {s : View} (old : Processed ok.atlas done s)
    (known : i ∈ st.hist.seen)
    (available : ∃ p, D.load (.inl (address st i)) = some p)
    (f : Nat → Nat) (table : Name (Fin M) → Item M)
    (attached : ∀ j ∈ st.hist.dag.atEvent i \ s,
      table (address st j) = CatchUp.moveItem f (incoming st.hist j)) :
    let z := ok.run done (.inl (address st i))
    let ids := z.order.filterMap (label D st)
    Boundary.Topo st.hist.dag ((s ∪ st.hist.dag.atEvent i) \ s) ids ∧
      payload table z = (packets st.hist ids).map (CatchUp.moveItem f) := by
  have top := (ok.local_order old known available).1
  have same : (s ∪ st.hist.dag.atEvent i) \ s = st.hist.dag.atEvent i \ s := by
    ext
    simp only [Finset.mem_sdiff,Finset.mem_union]
    tauto
  dsimp only [payload]
  refine ⟨by rw [same]; exact top,?_⟩
  rw [ok.names_eq done available,List.map_map,packets,List.map_map]
  apply List.map_congr_left
  intro j hj
  apply attached
  rw [← top.listed]
  exact List.mem_toFinset.mpr hj

theorem Verified.delivery (ok : Verified sign st hs cert D)
    (old : Processed ok.atlas done (st.hist.inbox x))
    (rep : Range.Index.Represents st.hist.dag st.hist.event (st.hist.inbox x) idx)
    (hit : Ledger.plan st r = .receive x i)
    (available : ∃ p, D.load (.inl (address st i)) = some p)
    (m : CatchUp.Marks M) (f : Nat → Nat) (table : Name (Fin M) → Item M)
    (attached : ∀ j ∈ st.hist.dag.atEvent i \ st.hist.inbox x,
      table (address st j) = CatchUp.moveItem f (incoming st.hist j)) :
    let g := st.hist
    let s := g.inbox x
    let h := (Ledger.step st r).hist
    let t := h.inbox x
    let z := ok.run done (.inl (address st i))
    let src := CatchUp.moveSource f (CatchUp.Source.load g s idx x)
    let as := payload table z
    let out := CatchUp.run x m src (binding g s) (rows g s) as
    Processed ok.atlas z.done t ∧ as.length = (t \ s).card ∧
      out.keys = rows h t ∧ out.slots = (Stage.listAt h t).map f ∧
      out.frames ≤ CatchUp.budget (Roster.roster h t).card as.length := by
  obtain ⟨_,_,known,_,eq,_⟩ := Ledger.receive_origin hit
  obtain ⟨top,inputs⟩ := ok.input old known available f table attached
  have same : (Ledger.step st r).hist.inbox x = st.hist.inbox x ∪ st.hist.dag.atEvent i := by
    rw [eq,History.receive_inbox _ _ _ known]
  have len : (payload table (ok.run done (.inl (address st i)))).length =
      ((Ledger.step st r).hist.inbox x \ st.hist.inbox x).card := by
    rw [same,inputs,List.length_map,packets,List.length_map,
      ← top.listed,List.toFinset_card_of_nodup top.nodup]
  dsimp only
  refine ⟨by rw [same]; exact (ok.local_order old known available).2,len,?_⟩
  rw [len,inputs]
  exact CatchUp.delivery_local rep hit m top f

end Named
end BeeKEMVariants.Dynamic.HistoryPull
