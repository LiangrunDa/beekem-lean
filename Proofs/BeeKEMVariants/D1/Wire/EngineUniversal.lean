module

public import Proofs.BeeKEMVariants.D1.Wire.EngineService

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Engine

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage

open ScalarTransfer.KeyLaw UniformEntry Birth
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {bank : Bank Q} {e : ℕ → Fin Q} {key : Code Word}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Frontier.Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}

open D1Traverse.Address

theorem ready_service (f : Codec.Field key) (wit : Stream.Witness p x c d k w clock u X I)
    (sim : Stream.Simulates S W z c d)
    (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a)
    (slots : Slots (Play.actual z x c X k (Play.threshold Q M false) I) q a e)
    {ram : Memory} (space : Space ram Q M) {is : List ℕ}
    (all : is.toFinset = inbox (Play.actual z x c X k (Play.threshold Q M false) I) q a)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z) (group auth : Word) :
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    let msg := Stream.old (Stream.sampled p d x k w clock u q.val).pub a.author
    let mem := load (files e msg is) ram
    let src := select tr q a e
    let o := serve p.program z (S.pairs z).length (bits z) (view mem.val) a.row.isSome
      (e (tr.idx q).state.hist.rank) src (u q) x f (Meta.record tr q a 0) group auth
    Served p x d k w clock u tr X q a e key group auth o := by
  dsimp only
  rw [(wit.prefixes q.val q.isLt.le).old_packets]
  apply service f wit sim pub slots _ valid pos group auth
  exact start space all
    (fun i hi j hj ↦ slots i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj)) _

structure Complete (p : Frontier.Inputs S W m t r) (x : Fin M)
    (c : Client M (P z).PK (P z).SK (Bits (bits z)) A) (d : Client M Word Word Word A)
    (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (X : Embedding.Draws S z (Q*(M+1))) (I : Addr Q M → Bits (bits z))
    (f : Codec.Field key) : Prop where
  witness : Stream.Witness p x c d k w clock u X I
  off : ∀ q : Fin Q,
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    (tr.idx q).event (tr.cmd q) = Option.none → ∀ group auth : Word,
      Stream.dispatch p d x k w clock u key group auth q = Option.none ∧
        asWork (bits z) idle.result = Stream.emittedAt p d x k w clock u q ∧
        idle.stop = Stream.consume d (S.pairs z).length (bits z)
          (Stream.sampled p d x k w clock u q.val)
  on : ∀ (q : Fin Q) (a : Variants.C1.Event (Fin M)),
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    tr.Posted q a → ∀ (π : Equiv.Perm (Fin Q)) (is : List ℕ), is.toFinset = inbox tr q a →
      ∀ group auth : Word,
        let e := exampleSlots q π
        let msg := Stream.old (Stream.sampled p d x k w clock u q.val).pub a.author
        let mem := load (files e msg is) (empty Q M)
        let o := serve p.program z (S.pairs z).length (bits z) (view mem.val) a.row.isSome
          (e (tr.idx q).state.hist.rank) (select tr q a e) (u q) x f
          (Meta.record tr q a 0) group auth
        Served p x d k w clock u tr X q a e key group auth o

theorem complete (f : Codec.Field key) (wit : Stream.Witness p x c d k w clock u X I)
    (sim : Stream.Simulates S W z c d)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z) :
    Complete p x c d k w clock u X I f := by
  refine ⟨wit,?_,?_⟩
  · intro j tr none group auth
    exact no_dispatch wit sim j none key group auth
  intro j a tr pub π is covers group auth
  exact ready_service f wit sim pub (slots_possible tr pub π)
    (space_empty _ _) covers valid pos group auth

end BeeKEMVariants.Dynamic.D1Wire.Engine
