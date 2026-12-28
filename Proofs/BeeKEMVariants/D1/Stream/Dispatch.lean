module

public import Proofs.BeeKEMVariants.D1.Stream.Track

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire

variable {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    (ok : Witness p x c d k w clock u X I) (sim : Simulates S W z c d)

open D1Wire.Entropy ScalarTransfer.KeyLaw UniformEntry

def assemble (anchor : Fin M) (v : Command M) (s : Feedback.Log Q M) (q : Fin Q)
    (a : Variants.C1.Event (Fin M)) {b : ℕ} (out : Work (D1Wire.Entropy.Result b))
    (key : Code Word) (group auth : Word) : Work Word :=
  let bytes := write key (fixed id b) out.value.patch
  let i := s.idx.state.count a.author+1
  let frame := Feedback.main s q v a i bytes group auth
  ⟨Meta.encode anchor frame,out.cost⟩

def sendNow (d : Client M Word Word Word A) (anchor : Fin M) (C : Local)
    (z n b : ℕ) (key : Code Word) (group auth : Word) (q : Fin Q)
    (y : Frame Q M A × Feedback.Log Q M) (u : ℕ → Bool) : Option (Work Word) :=
  let v := d.move y.1.memory
  (y.2.idx.event v).map fun a ↦
    assemble anchor v y.2 q a (issue d C z n b y.1 u) key group auth

def dispatch (p : Inputs S W m t r) (d : Client M Word Word Word A) (x : Fin M) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (key : Code Word) (group auth : Word) (q : Fin Q) :=
  sendNow d x p.program z (S.pairs z).length (bits z) key group auth q
    (tracking p d x k w clock u q.val) (u q)

variable {key : Code Word} (group auth : Word)

include ok sim
theorem Witness.pack_size (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1)) :
    (write key (fixed id (bits z)) (emittedAt p d x k w clock u q).value.patch).length =
      Meta.keySize (Play.actual z x c X k (Play.threshold Q M false) I) q a key := by
  rw [ok.published sim pub,D1Wire.Entropy.actual]
  dsimp only
  rw [write_represent]
  exact Meta.message_size (W := W) _ (X := X) rfl pub valid [] []

theorem Witness.dispatch_eq (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1)) :
    dispatch p d x k w clock u key group auth q =
      some (Meta.submit p (Play.actual z x c X k (Play.threshold Q M false) I)
        X q a key group auth) := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  unfold dispatch sendNow
  rw [ok.tracks sim _ q.isLt.le]
  dsimp only
  rw [Feedback.public_idx,(ok.prefixes q.val q.isLt.le).command sim,pub]
  change some (assemble x (tr.cmd q) (Feedback.publicLog tr q.val) q a
    (emittedAt p d x k w clock u q) key group auth) = _
  dsimp only [assemble]
  rw [Feedback.public_idx,Feedback.main_eq tr group auth pub,
    ok.pack_size sim pub valid]
  exact congrArg some (ok.emitted sim pub key
    (Meta.preamble tr.anchor group (Meta.info tr q a key) auth) auth)

theorem Witness.skips (q : Fin Q) (key : Code Word)
    (none : ((Play.actual z x c X k (Play.threshold Q M false) I).idx q).event
      ((Play.actual z x c X k (Play.threshold Q M false) I).cmd q) = Option.none) :
    dispatch p d x k w clock u key group auth q = Option.none := by
  unfold dispatch sendNow
  rw [ok.tracks sim _ q.isLt.le]
  dsimp only
  rw [Feedback.public_idx,(ok.prefixes q.val q.isLt.le).command sim,none]
  rfl

end BeeKEMVariants.Dynamic.Stream
end
