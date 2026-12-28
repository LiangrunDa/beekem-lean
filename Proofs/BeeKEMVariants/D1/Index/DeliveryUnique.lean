module

public import Proofs.BeeKEMVariants.D1.Index.Directory
public import Proofs.BeeKEMVariants.D1.Wire.Codec

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Wire

variable {Q M z n : ℕ} {q j : Fin Q} {a c : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}
    {group : Word} {main aux : Meta.Tags M} {v w : Meta.Frame (Fin M)}

theorem all_posts (h : Meta.Produced tr W n k group main aux v) :
    Meta.Produced tr W Q k group main aux v := by
  rcases h with ⟨q,_,rest⟩ | ⟨q,_,rest⟩
  · exact .inl ⟨q,q.isLt,rest⟩
  exact .inr ⟨q,q.isLt,rest⟩

theorem issued (h : Meta.Produced tr W n k group main aux v) :
    Head.LocalName.Hot.OnWire (Meta.localToken M) tr.anchor (Meta.requests tr Q)
      (Meta.cachePacket v) := by
  rw [Meta.local_pool tr le_rfl]
  exact (Meta.pool_iff tr le_rfl W k group main aux _).mpr ⟨v,all_posts tr h,rfl⟩

theorem publication_unique (p : tr.Posted q a) (r : tr.Posted j c)
    (same : (Meta.causal tr q a).name = (Meta.causal tr j c).name) : q = j ∧ a = c := by
  have inQ := (Recover.later_history tr p q.isLt le_rfl).seen
    (show (tr.idx q).state.hist.rank ∈ ((tr.idx q).state.hist.publish a).seen from
      Finset.mem_insert_self ..)
  have inJ := (Recover.later_history tr r j.isLt le_rfl).seen
    (show (tr.idx j).state.hist.rank ∈ ((tr.idx j).state.hist.publish c).seen from
      Finset.mem_insert_self ..)
  rw [← Meta.causal_stable tr p q.isLt le_rfl,← Meta.causal_stable tr r j.isLt le_rfl] at same
  have rank := Head.LocalName.address_injective (tr.sound Q le_rfl).valid inQ inJ same
  have time : q = j := Option.some.inj
    ((tr.birth p).symm.trans ((congrArg (Birth.lookup tr.flags) rank).trans (tr.birth r)))
  subst j
  change (tr.idx q).event (tr.cmd q) = some a at p
  change (tr.idx q).event (tr.cmd q) = some c at r
  exact ⟨rfl,Option.some.inj (p.symm.trans r)⟩

theorem letter_unique {l r : Ledger.State (Fin M)} {f g : Head.Note (Fin M) Unit}
    (same : Meta.cachePacket (Meta.letter l group aux f) =
      Meta.cachePacket (Meta.letter r group aux g)) :
    Meta.letter l group aux f = Meta.letter r group aux g := by
  let rebuild := fun a : Head.LocalName.Note (Fin M) Unit ↦
    (⟨group,⟨⟨(a.signer,a.seq),a.body⟩,.inl ()⟩,[],aux a.signer a.seq⟩ : Meta.Frame (Fin M))
  exact congrArg rebuild (Head.LocalName.Packet.aux.inj same)

theorem frame_unique {u : ℕ} (p : Meta.Produced tr W n k group main aux v)
    (r : Meta.Produced tr W u k group main aux w)
    (same : (Meta.cachePacket v).id = (Meta.cachePacket w).id) : v = w := by
  have packets := (issued tr p).unique (issued tr r) same
  rcases p with ⟨q,_,a,pub,rfl⟩ | ⟨q,_,y,i,rs,_,_,rfl⟩ <;>
    rcases r with ⟨j,_,c,post,rfl⟩ | ⟨j,_,z',i',rs',_,_,rfl⟩
  · obtain ⟨rfl,rfl⟩ := publication_unique tr pub post (Sum.inl.inj same)
    rfl
  · contradiction
  · contradiction
  exact letter_unique packets

end BeeKEMVariants.Dynamic.Delivery
