module

public import Proofs.BeeKEMVariants.D1.Wire.PagedOnline

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

open ScalarTransfer.KeyLaw UniformEntry Birth
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    {mem : PublicRAM} {is : List ℕ} {e : ℕ → Fin Q} {key : Code Word}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Addr Q M → Bits (bits z)}
    {d : Client M Word Word Word A}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {p : Frontier.Inputs S W m t r} {x : Fin M} {k : ℕ}
    {w : ℕ → Bool} {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}

open TraceGate

@[simp] theorem Result.no_extra (v : Result Q) : v.paid 0 = v.ticks := by simp [Result.paid]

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
  direct : ∀ (q : Fin Q) (a : Variants.C1.Event (Fin M)),
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    tr.Posted q a → ∀ is : List ℕ, is.toFinset = inbox tr q a →
      ∀ (h : ℕ → ℕ × ℕ) (raw : ℕ → Bin (Packet Word Word)) (group auth : Word),
        let msg := Stream.old (Stream.sampled p d x k w clock u q.val).pub a.author
        let old := RAM.replay M (RAM.start h raw) (arrivals msg [] is)
        let src := select tr q a (number q (first is))
        old.val.heads = is.toFinset.card ∧
          old.val.used = 2*volume ((first is).map msg)+3*is.toFinset.card ∧
          old.ticks = allocation msg is+8*is.length+1 ∧
          ∃ room : old.val.heads < Q,
            let v := submit p.program z (S.pairs z).length (bits z) old.val a.row.isSome room
              src (u q) x f (Meta.record tr q a 0) group auth
            Publication p x d k w clock u tr X q a is key group auth old.val v
  authenticated : ∀ (q : Fin Q) (a : Variants.C1.Event (Fin M)),
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    tr.Posted q a → ∀ is : List ℕ, is.toFinset = inbox tr q a →
      ∀ vs : List (Gate.File M), Received tr W q a key vs is →
        ∀ (boot : Gate.Boot M) (station : Fin M) (check : Meta.Auth M) (group auth : Word),
        Gate.Confirmed station check group vs →
        let t := Gate.input station f (bits z) check group boot.begin (Gate.encoded station vs)
        Gate.Checked (scope tr q a) (names tr q) (extended tr W q a) is station vs t ∧
          Request p x d k w clock u tr X q a is f group auth t.state

theorem complete (f : Codec.Field key) (wit : Stream.Witness p x c d k w clock u X I)
    (sim : Stream.Simulates S W z c d) (raw : key.raw = id)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z) : Complete p x c d k w clock u X I f := by
  refine ⟨wit,?_,?_,?_⟩
  · intro j tr none group auth
    exact no_dispatch wit sim j none key group auth
  · intro j a tr pub ids all h init group auth
    obtain ⟨old,heads,used,ticks⟩ := installed M
      (Stream.old (Stream.sampled p d x k w clock u j.val).pub a.author) ids h init
    exact ⟨heads,used,ticks,service f wit sim pub all old valid pos group auth⟩
  intro j a tr pub ids all vs got boot station check group auth yes
  obtain ⟨prepared,fits⟩ := got.bills f p (X := X) rfl rfl raw valid pos station
  have checked := Gate.check boot (disjoint pub) got.extend prepared fits yes
  obtain ⟨_,ready⟩ := checked.online
  exact ⟨checked,online f wit sim pub all ready valid pos group auth⟩

end BeeKEMVariants.Dynamic.D1Wire.Paged
