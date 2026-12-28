module

public import Proofs.BeeKEMVariants.D1.Stream.Posted

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry
open Cslib Turing.MultiTapeTM

variable (p : Inputs S W m t r) (x : Fin M) (c : Client M (P z).PK (P z).SK (Bits (bits z)) A)
    (d : Client M Word Word Word A) (k : ℕ)
    (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (X : Embedding.Draws S z (Q*(M+1))) (I : Addr Q M → Bits (bits z))

structure Account (key : Code Word) : Prop extends Witness p x c d k w clock u X I where
  published : let tr := Play.actual z x c X k (Play.threshold Q M false) I
    ∀ {q : Fin Q} {a}, tr.Posted q a → ∀ group tags, ∃ out,
      primary p d x k w clock u key group tags q = some out ∧
      Publication (S := S) tr W q a key group (tagAt tr tags q a) out ∧
      consume d (S.pairs z).length (bits z) (sampled p d x k w clock u q.val) =
        out.cost.randomBits (S.pairs z).length (bits z)
  silent : let tr := Play.actual z x c X k (Play.threshold Q M false) I
    ∀ q, (tr.idx q).event (tr.cmd q) = none →
      consume d (S.pairs z).length (bits z) (sampled p d x k w clock u q.val) = 0 ∧
      ∀ group tags, primary p d x k w clock u key group tags q = none
  bill : let tr := Play.actual z x c X k (Play.threshold Q M false) I
    ∀ n ≤ Q, ∀ group tags aux,
      let ps := allPapers tr n
      let sum := accumulate tr n fun q a ↦ budget tr q a key group (tagAt tr tags q a)
      total p d x k w clock u key n group tags aux ≤ sum +
        (extras group aux ps + 7*overlaps tr n*largest (tr.base n).state tr.anchor group aux ps)

theorem account {key : Code Word} (raw : key.raw = id)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (ok : Witness p x c d k w clock u X I) (sim : Simulates S W z c d) :
    Account p x c d k w clock u X I key := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  refine ⟨ok,?_,?_,?_⟩
  · intro run q a pub group tags
    let auth := tagAt tr tags q a
    have whole := Meta.deliver p tr (X := X) rfl rfl pub raw valid group auth
    exact ⟨_,ok.primary sim group tags pub valid,whole,
      (ok.consumes sim pub).trans whole.core.random_bits.symm⟩
  · intro run q absent
    exact ⟨(ok.quiet sim absent).2, fun group tags ↦
      ok.skips sim group (label d (tracking p d x k w clock u q.val).1 tags) q key absent⟩
  · intro run n le group tags aux
    rw [ok.total_eq sim group tags n le aux valid]
    exact submitted_bound p tr (X := X) rfl rfl valid n group tags aux

theorem accounts :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      ∀ {Q M z : ℕ} {A : Type} {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
        {d : Client M Word Word Word A}, Simulates S W z c d →
        ∀ (x : Fin M) k w (clock : Fin Q → Bits (bits z)) u,
          ∃ X I, Account p x c d k w clock u X I (padded id (cap z)) := by
  obtain ⟨cap,time,valid⟩ := public_width p
  refine ⟨cap,time,?_⟩
  intro Q M z A c d sim x k w clock u
  obtain ⟨X,I,ok⟩ := witness p sim x k w clock u
  exact ⟨X,I,account p x c d k w clock u X I rfl (valid z) ok sim⟩

end BeeKEMVariants.Dynamic.Stream
end
