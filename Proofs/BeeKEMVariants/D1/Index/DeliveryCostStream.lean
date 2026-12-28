module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostConsequences

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery.Accounting

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT.Frontier PPT.Frontier.Fields ScalarTransfer.KeyLaw UniformEntry
open Cslib Turing.MultiTapeTM

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
    {S : Setup P bits} {W : Wire P} {A : Type}

def Prefixes (p : Inputs S W m t r) (x : Fin M)
    (c : Client M (P z).PK (P z).SK (Bits (bits z)) A)
    (d : Client M Word Word Word A) (k : ℕ) (w : ℕ → Bool)
    (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (X : Embedding.Draws S z (Q*(M+1))) (I : Birth.Addr Q M → Bits (bits z))
    (key : Code Word) (f : Codec.Field key) : Prop :=
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  ∀ n ≤ Q, ∀ (group : Word) (main aux : Meta.Tags M) (sites : Finset (Fin M))
    (us : Fin M → List Word) (dev : Fin M → Site M),
    Legit sites us dev (Meta.Produced tr W n key group main aux) group →
    Costs tr sites us dev W n key group main aux f
      (Stream.total p d x k w clock u key n group main aux)
      (Codec.submittedTicks f p tr X n group main aux)

theorem account {p : Inputs S W m t r} {x : Fin M}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {d : Client M Word Word Word A} {k : ℕ} {w : ℕ → Bool}
    {clock : Fin Q → Bits (bits z)} {u : Fin Q → ℕ → Bool}
    {X : Embedding.Draws S z (Q*(M+1))} {I : Birth.Addr Q M → Bits (bits z)}
    {key : Code Word} (bill : Stream.Account p x c d k w clock u X I key)
    (sim : Stream.Simulates S W z c d) (raw : key.raw = id)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z) (f : Codec.Field key) :
    Prefixes p x c d k w clock u X I key f := by
  unfold Prefixes
  intro tr n le group main aux sites us dev legit
  exact costs tr sites us dev p (X := X) rfl rfl valid raw pos f le legit
    (bill.exact sim group main aux le) (bill.toWitness.total_eq sim group main n le aux valid)

theorem uniform (p : Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      (∀ z (v : Seed S z), (W.pk z (generate S z v).1).length ≤ cap z) ∧
      ∀ {Q M z : ℕ} {A : Type}
        {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
        {d : Client M Word Word Word A},
        Stream.Simulates S W z c d → ∀ (x : Fin M) (k : ℕ) (w : ℕ → Bool)
        (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool),
        ∃ X I, Stream.Account p x c d k w clock u X I (padded id (cap z)) ∧
          Prefixes p x c d k w clock u X I (padded id (cap z)) (Codec.paddedField (cap z)) := by
  obtain ⟨cap,time,all,_⟩ := Delivery.uniform p
  refine ⟨cap,time,all,?_⟩
  intro Q M z A c d sim x k w clock u
  obtain ⟨X,I,path⟩ := Stream.witness p sim x k w clock u
  let key := padded id (cap z)
  have pos : 0 < key.width + bits z := by change 0 < cap z+1+bits z; omega
  have bill := Stream.account (key := key) p x c d k w clock u X I rfl (all z) path sim
  exact ⟨X,I,bill,account bill sim rfl (all z) pos (Codec.paddedField (cap z))⟩

end BeeKEMVariants.Dynamic.Delivery.Accounting
