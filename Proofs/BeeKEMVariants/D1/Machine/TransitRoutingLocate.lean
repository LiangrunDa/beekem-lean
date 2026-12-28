module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingDirectory

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Routing

open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

open Head.LocalName (Ptr Name Packet)

theorem Aligned.main_index (h : Aligned I g a x y v X tr p)
    {n : ℕ} (le : n ≤ q z+1)
    (prior : ∀ i : Fin (q z+1), i.val < n → ∃ req, tr.cmd i = .inr req)
    (seen : j ∈ (tr.base n).state.hist.seen) :
    ∃ f, fetch tr.anchor n (history S W true tr n)
      (.inl (Head.LocalName.address (tr.base n).state j)) = some f ∧
      (Meta.cachePacket f).id = .inl (Head.LocalName.address (tr.base n).state j) ∧
      Meta.encode tr.anchor f ∈ slots n (history S W true tr n) ∧ f.fits ∧ f.group = g.group z := by
  obtain ⟨b,lt,hit,_⟩ := (tr.sound n le).old seen
  obtain ⟨e,pub⟩ := Option.isSome_iff_exists.mp (Birth.lookup_real hit)
  have born := (tr.certified b).born (u := tr.cmd b) rfl pub
  have rank := Birth.lookup_unique hit born
  obtain ⟨f,found,same,mem,fit,group⟩ := h.fetch_one le prior (Meta.archive_real tr pub lt le)
  have address : (Meta.causal tr b e).name = Head.LocalName.address (tr.base n).state j := by
    rw [←Meta.causal_stable tr pub lt le,rank]
    rfl
  refine ⟨f,?_,?_,mem,fit,group⟩
  · rw [←address]
    exact found
  rw [same,←address]
  rfl

theorem Aligned.retrievable (h : Aligned I g a x y v X tr p)
    (cmd : tr.cmd i = .inr req) (got : Send.received tr i d j)
    {label : Word} (member : label ∈ inspect (q z+1) tr.anchor i.val
      (history S W true tr (i.val+1))) :
    let old := right (history S W true tr (i.val+1))
    ∃ u : Name (Fin (m z+1)), ∃ f,
      Counts.name u = label ∧ fetch tr.anchor i.val old (.inl u) = some f ∧
      (Meta.cachePacket f).id = .inl u ∧ Meta.encode tr.anchor f ∈ slots i.val old ∧
      f.fits ∧ f.group = g.group z := by
  rw [h.active cmd got,delivery_inbox cmd got] at member
  obtain ⟨k,mem,eq⟩ := List.mem_map.mp member
  rw [Finset.mem_sort] at mem
  rw [Send.received,cmd,Stage.Index.plan] at got
  have known := (Ledger.receive_origin got).2.2.1
  have seen := (tr.idx i).state.hist.dag.event_subset (tr.idx i).state.hist.closed known
    (Finset.mem_sdiff.mp mem).1
  rw [tr.old] at seen
  obtain ⟨f,found,id,saved,fit,group⟩ := h.main_index i.isLt.le
    (fun j lt ↦ all_before tr cmd j lt.le) seen
  rw [tr.old] at eq
  rw [update_cell cmd S W,right_pair]
  exact ⟨_,f,eq,found,id,saved,fit,group⟩

end Routing
end BeeKEMVariants.Dynamic.D1Transit
