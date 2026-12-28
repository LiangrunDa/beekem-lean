module

public import Proofs.BeeKEMVariants.D1.Stream.EverySend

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

def ready (M : ℕ) (messages : ℕ → Patch Word Word) (is : List ℕ) :=
  Paged.RAM.replay M (Paged.RAM.start (fun _ ↦ (0,0)) (fun _ ↦ .blank))
    (Paged.arrivals messages [] is)

def Started (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (f : Codec.Field key) (group : Word) (tags : Tags M) (posted : Fin Q → Word)
    (is : List ℕ) (v : Paged.Result Q) :=
  let messages := old (sampled p d x k w clock u q.val).pub a.author
  let init := ready M messages is
  let mem := init.val
  let auth := tagAt tr tags q a
  let src := Engine.select tr q a (Paged.number q (Paged.first is))
  mem.heads = is.toFinset.card ∧
  mem.used = 2*Paged.volume ((Paged.first is).map messages)+3*is.toFinset.card ∧
  init.ticks = Paged.allocation messages is + 8*is.length + 1 ∧
  (∃ room : mem.heads < Q, v = Paged.submit p.program z (S.pairs z).length (bits z) mem
    a.row.isSome room src (u q) x f (Meta.record tr q a 0) group auth) ∧
  Paged.Publication p x d k w clock u tr X q a is key group auth mem v ∧
  Outgoing tr q a key group auth (S.pairs z).length mem v ∧
  v.out.sent.bytes = posted q ∧
  primary p d x k w clock u key group tags q = some v.out.sent.work

variable {p d x k w clock u tr X}
variable {f : Codec.Field key} {group : Word} {tags : Tags M} {posted : Fin Q → Word}

theorem start (all : EverySend p d x k w clock u tr X f group tags posted)
    (pub : tr.Posted q a) {is : List ℕ} (covers : is.toFinset = Engine.inbox tr q a) :
    ∃ v, Started p d x k w clock u tr X q a f group tags posted is v := by
  let msg := old (sampled p d x k w clock u q.val).pub a.author
  obtain ⟨installed,size,stores,work⟩ := Paged.installed M msg is
    (fun _ ↦ (0,0)) (fun _ ↦ .blank)
  obtain ⟨room,out⟩ := all q a pub is covers _ installed
  exact ⟨_,size,stores,work,⟨room,rfl⟩,out⟩
end Charge

end BeeKEMVariants.Dynamic.Stream
end
