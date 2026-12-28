module

public import Proofs.BeeKEMVariants.D1.Tables.HistoryMeter
public import Proofs.BeeKEMVariants.D1.Tables.HistoryStamp
public import Proofs.BeeKEMVariants.D1.Tables.HistoryDirectory

@[expose] public section

namespace BeeKEMVariants.Dynamic.HistoryPull
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {V : Type}

namespace Named
open Head.LocalName HotRoster

variable {M i : Nat} {x : Fin M} {idx : Range.Index} {r : Request (Fin M)}
  {Sig : Type} {st : Ledger.State (Fin M)} {cert : Fin M → Head.Archive (Fin M) Sig}
  {hs : List (Head.Decode.Header (Fin M))} {sign : Head.Sign (Fin M) Sig}
  {D : Directory (Fin M) Sig} {done : Ptr (Fin M) → Bool} {db : Metadata M}

theorem Verified.online (ok : Verified sign st hs cert D)
    (good : Stamped st db) (old : Processed ok.atlas done (st.hist.inbox x))
    (rep : Range.Index.Represents st.hist.dag st.hist.event (st.hist.inbox x) idx)
    (hit : Ledger.plan st r = .receive x i)
    (available : ∃ p, D.load (.inl (address st i)) = some p)
    (m : CatchUp.Marks M) (addr : Name (Fin M) → Nat) (wire : Ptr (Fin M) → Nat) :
    let g := st.hist
    let s := g.inbox x
    let post := (Ledger.step st r).hist
    let t := post.inbox x
    let h := (t \ s).card
    let n := (Roster.roster post t).card
    let root : Ptr (Fin M) := .inl (address st i)
    let z := ok.run done root
    let src := CatchUp.moveSource (addr ∘ address st) (CatchUp.Source.load g s idx x)
    let as := payload (localize db addr) z
    let out := CatchUp.run x m src (binding g s) (rows g s) as
    let e := edges ok.graph z.order
    let a := (notes z).length
    let bytes := volume wire z.transfer
    Exact D ok.graph done root z ∧ Processed ok.atlas z.done t ∧
      as.length = h ∧ z.order.length = h + a ∧
      out.keys = rows post t ∧ out.slots = (Stage.listAt post t).map (addr ∘ address st) ∧
      out.frames + meter z wire as.length ≤ CatchUp.budget n h +
        bill e (h+a) h z.reserve.length z.transfer.length bytes := by
  obtain ⟨_,_,known,_⟩ := Ledger.receive_origin hit
  obtain ⟨after,len,keys,slots,bound⟩ := ok.delivery old rep hit available m
    (addr ∘ address st) (localize db addr) (good.attach addr known)
  obtain ⟨cost,_,_⟩ := ok.cost old known available wire
  obtain ⟨real,total⟩ := ok.lengths old known available
  have length := len
  rw [payload,List.length_map,real] at length
  rw [length] at cost total
  dsimp only
  refine ⟨ok.exact_run _ _,after,len,total,keys,slots,Nat.add_le_add ?_ ?_⟩
  · rw [len] at bound
    exact bound
  rw [payload,List.length_map,cost]

end Named
end BeeKEMVariants.Dynamic.HistoryPull
