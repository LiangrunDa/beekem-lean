module

public import Proofs.BeeKEMVariants.D1.Stream.Issue

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire D1Wire.Entropy

variable {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    (ok : Witness p x c d k w clock u X I) (sim : Simulates S W z c d)

def emittedAt (p : Inputs S W m t r) (d : Client M Word Word Word A) (x : Fin M) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool) (q : Fin Q) :=
  issue d p.program z (S.pairs z).length (bits z) (sampled p d x k w clock u q.val) (u q)

include ok sim

theorem Witness.quiet (none : ((Play.actual z x c X k (Play.threshold Q M false) I).idx q).event ((Play.actual z x c X k (Play.threshold Q M false) I).cmd q) = Option.none) :
    (emittedAt p d x k w clock u q) = done (silent (bits z)) ∧
      consume d (S.pairs z).length (bits z) (sampled p d x k w clock u q.val) = 0 := by
  unfold emittedAt issue consume
  rw [(ok.prefixes q.val q.isLt.le).posting sim,none]
  exact ⟨rfl,rfl⟩

theorem Witness.published (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a) :
    (emittedAt p d x k w clock u q) =
      actual (Play.actual z x c X k (Play.threshold Q M false) I) S W q a := by
  have value := (issue_value d p.program z (sampled p d x k w clock u q.val) (u q)).trans (ok.posts q)
  rw [material,pub] at value
  have cost : (emittedAt p d x k w clock u q).cost =
        (actual (Play.actual z x c X k (Play.threshold Q M false) I) S W q a).cost := by
    have yes := ok.prefixes q.val q.isLt.le
    unfold emittedAt issue
    rw [yes.posting sim,pub]
    dsimp only [D1Wire.Entropy.sample]
    rw [sparse_cost,yes.index,dirty_frame (Play.actual z x c X k (Play.threshold Q M false) I) pub]
    rfl
  exact congrArg₂ Work.mk value cost

theorem Witness.consumes (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a) :
    consume d (S.pairs z).length (bits z) (sampled p d x k w clock u q.val) =
      (3*((Play.actual z x c X k (Play.threshold Q M false) I).frame q).dirty.card + 2*a.row.isSome.toNat)*(S.pairs z).length +
        a.row.isSome.toNat*(bits z) := by
  rw [← issue_read d p.program z _ (u q)]
  change (emittedAt p d x k w clock u q).cost.randomBits _ _ = _
  rw [ok.published sim pub]
  rfl

theorem Witness.emitted (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a)
    (key : Code Word) (headBits auth : Word) :
    D1Wire.Entropy.emit key headBits auth (emittedAt p d x k w clock u q) =
      outgoing p (Play.actual z x c X k (Play.threshold Q M false) I) X q a key headBits auth := by
  rw [ok.published sim pub,← fromBlock_real p (Play.actual z x c X k (Play.threshold Q M false) I) (X := X) rfl rfl pub,D1Wire.Entropy.emit_eq]

end BeeKEMVariants.Dynamic.Stream
end
