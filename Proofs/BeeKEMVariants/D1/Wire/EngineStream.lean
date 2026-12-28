module

public import Proofs.BeeKEMVariants.D1.Wire.EngineActual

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

variable (f : Codec.Field key) (wit : Stream.Witness p x c d k w clock u X I)
    (sim : Stream.Simulates S W z c d)

include wit sim

theorem dispatch
    (pub : (Play.actual z x c X k (Play.threshold Q M false) I).Posted q a)
    (slots : Slots (Play.actual z x c X k (Play.threshold Q M false) I) q a e)
    (loaded : Loaded (W.pk z) List.ofFn (Play.actual z x c X k (Play.threshold Q M false) I)
      q a e bank)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (group auth : Word) :
    let tr := Play.actual z x c X k (Play.threshold Q M false) I
    let s := send p.program z (S.pairs z).length (bits z) bank a.row.isSome (here tr q a e)
      (u q) x f (Meta.record tr q a 0) group auth
    let out := Stream.emittedAt p d x k w clock u q
    s.exec.result.val = raw out.value ∧ asWork (bits z) s.exec.result = out ∧
      Stream.dispatch p d x k w clock u key group auth q = some s.work ∧
      Framed x (S.pairs z).length (bits z) key.width (tr.frame q).dirty.card
        a.row.isSome (Meta.message tr W q a key group auth)
        (Meta.submit p tr X q a key group auth) s := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  let machine := publish p.program z (S.pairs z).length (bits z) M bank
    a.row.isSome (here tr q a e) (u q)
  let out := Stream.emittedAt p d x k w clock u q
  have data : machine.result.val = raw out.value ∧ asWork (bits z) machine.result = out :=
    posted (wit.prefixes q.val q.isLt.le) sim pub slots loaded p.program _ _ _
  have actual : out = Entropy.actual tr S W q a := wit.published sim pub
  have patch : machine.result.val.patch = (transmit p tr X q a).value := by
    rw [data.1,actual,transmit_eq p tr rfl (X := X) rfl pub]
    rfl
  have size := (here_aligned (W.pk z) List.ofFn tr pub slots loaded).size
  have complete := framed f p tr (X := X) rfl rfl pub valid group auth (u q) size patch
  refine ⟨data.1,data.2,?_,complete⟩
  exact (wit.dispatch_eq sim group auth pub valid).trans (congrArg some complete.work.symm)

theorem no_dispatch (q : Fin Q)
    (none : ((Play.actual z x c X k (Play.threshold Q M false) I).idx q).event
      ((Play.actual z x c X k (Play.threshold Q M false) I).cmd q) = Option.none)
    (key : Code Word) (group auth : Word) :
    Stream.dispatch p d x k w clock u key group auth q = Option.none ∧
      asWork (bits z) idle.result = Stream.emittedAt p d x k w clock u q ∧
      idle.stop = Stream.consume d (S.pairs z).length (bits z)
        (Stream.sampled p d x k w clock u q.val) := by
  obtain ⟨eq,off⟩ := wit.quiet sim none
  exact ⟨wit.skips sim group auth q key none,eq.symm,off.symm⟩

end BeeKEMVariants.Dynamic.D1Wire.Engine
