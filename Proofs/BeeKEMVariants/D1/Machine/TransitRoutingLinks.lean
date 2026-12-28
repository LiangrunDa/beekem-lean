module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingLocate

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

open Head.LocalName
variable {U : Type} [DecidableEq U] {sign : Head.Sign U Unit}
    {st : Ledger.State U} {hs : List (Head.Decode.Header U)}
    {cert : U → Head.Archive U Unit} {f : Packet U Unit} {id : Ptr U}

theorem bound_links (ok : Public sign st hs cert)
    (author : U) (rs : List Head.Link)
    (real : ∀ j, Head.Link.real j ∈ rs → j ∈ st.hist.seen)
    (aux : ∀ k, Head.Link.note k ∈ rs → k < (cert author).length)
    (hit : id ∈ (links (address st) rs).map (ptr author)) :
    ∃ p, Pool st hs cert p ∧ p.id = id := by
  obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨edge,inList,rfl⟩ := List.mem_map.mp mem
  cases edge with
  | real j =>
    obtain ⟨h,hm,num⟩ := ok.covered j (real j inList)
    refine ⟨_,.main hm,?_⟩
    rw [←num]
    rfl
  | note k =>
    have seen : k ∈ (cert author).map Head.Note.seq := by
      rw [(ok.notes author).sequence,List.mem_reverse,List.mem_range]
      exact aux k inList
    obtain ⟨p,hm,num⟩ := List.mem_map.mp seen
    obtain ⟨_,who,_⟩ := (ok.notes author).readback st.hist.dag p hm
    refine ⟨_,.aux hm,?_⟩
    change Sum.inr (p.signer,p.seq) = Sum.inr (author,k)
    rw [who,num]

theorem linked (ok : Public sign st hs cert) (made : Pool st hs cert f)
    (hit : id ∈ f.refs) : ∃ p, Pool st hs cert p ∧ p.id = id := by
  cases made with
  | @main h mem =>
    have origin := ok.origins h mem
    change id ∈ (links (address st) h.refs).map (ptr (address st h.number).1) at hit
    rw [address_author,origin.author] at hit
    exact bound_links ok h.author h.refs
      (fun j hj ↦ st.hist.closed _ origin.known (origin.real j hj)) origin.count hit
  | @aux y p mem =>
    obtain ⟨lt,who,_,_,safe,_⟩ := (ok.notes y).readback st.hist.dag p mem
    change id ∈ (links (address st) p.body).map (ptr p.signer) at hit
    rw [who] at hit
    exact bound_links ok y p.body
      (fun j hj ↦ st.hist.sub y (safe _ hj))
      (fun k hk ↦ lt_trans (show k < p.seq from safe _ hk) lt) hit

open D1Wire

theorem available_ref {M Q n : ℕ} {α β γ A : Type}
    (tr : Stage.Trace Q M α β γ A) (le : n ≤ Q)
    {packet : Meta.Item M} {ref : Ptr (Fin M)}
    (made : Meta.pool tr n packet) (hit : ref ∈ packet.refs) :
    ∃ p, Meta.pool tr n p ∧ p.id = ref := by
  unfold Meta.pool at made ⊢
  rw [←Meta.requests_run tr n le] at made ⊢
  exact linked (Head.LocalName.actual (Meta.token M) tr.anchor (Meta.requests tr n)) made hit

end Routing
end BeeKEMVariants.Dynamic.D1Transit
