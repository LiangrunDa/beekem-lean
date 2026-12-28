module

public import Proofs.BeeKEMVariants.D1.Stream.Handed
public import Proofs.BeeKEMVariants.D1.Stream.Physical

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Charge
open D1Wire D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry
variable {α β γ : Type} {q : Fin Q} {a : Variants.C1.Event (Fin M)}

variable {key : Code Word} {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
  {I : Addr Q M → Bits (bits z)}

variable (p : Inputs S W m t r) (d : Client M Word Word Word A) (x : Fin M)
    (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (X : Embedding.Draws S z (Q*(M+1)))

def EverySend (f : Codec.Field key) (group : Word) (tags : Tags M) (posted : Fin Q → Word) :=
  ∀ (q : Fin Q) (a : Variants.C1.Event (Fin M)), tr.Posted q a →
    ∀ (is : List ℕ), is.toFinset = Engine.inbox tr q a →
    ∀ (mem : Paged.PublicRAM),
    Paged.Layout (Paged.catalog M (old (sampled p d x k w clock u q.val).pub a.author) is) mem →
    ∃ room : mem.heads < Q,
      let auth := tagAt tr tags q a
      let src := Engine.select tr q a (Paged.number q (Paged.first is))
      let v := Paged.submit p.program z (S.pairs z).length (bits z) mem a.row.isSome room
        src (u q) x f (Meta.record tr q a 0) group auth
      Paged.Publication p x d k w clock u tr X q a is key group auth mem v ∧
      Outgoing tr q a key group auth (S.pairs z).length mem v ∧
      v.out.sent.bytes = posted q ∧
      primary p d x k w clock u key group tags q = some v.out.sent.work

variable {p d x k w clock u X}

theorem every_send (f : Codec.Field key)
    (wit : Witness p x c d k w clock u X I) (sim : Simulates S W z c d)
    (ok : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z)
    (group : Word) (tags : Tags M) (posted : Fin Q → Word)
    (records : ∀ i : Fin Q, ∀ e, (Play.actual z x c X k (Play.threshold Q M false) I).Posted i e →
      (primary p d x k w clock u key group tags i).map Work.value = some (posted i)) :
    EverySend p d x k w clock u (Play.actual z x c X k (Play.threshold Q M false) I)
      X f group tags posted := by
  intro j e pub is covers ram ready
  let t := Play.actual z x c X k (Play.threshold Q M false) I
  let label := tagAt t tags j e
  obtain ⟨room,h⟩ := Paged.service f wit sim pub covers ready ok pos group label
  have same := wit.primary sim group tags pub ok
  dsimp only at h same
  rw [← h.frame.frame.work] at same
  have frame := records j e pub
  rw [same] at frame
  exact ⟨room,h,outgoing pub rfl rfl ok h,Option.some.inj frame,same⟩
end Charge

end BeeKEMVariants.Dynamic.Stream
end
