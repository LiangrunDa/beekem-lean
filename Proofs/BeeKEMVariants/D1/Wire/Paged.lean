module

public import Proofs.BeeKEMVariants.D1.Wire.PagedSpace

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Wire.Paged

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Controller Stage
open Engine Heap

open ScalarTransfer.KeyLaw UniformEntry Birth
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib Turing.MultiTapeTM

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem uniform (p : Frontier.Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      (∀ z (v : Seed S z), (W.pk z (generate S z v).1).length ≤ cap z) ∧
      ∀ {Q M z : ℕ} {A : Type}
        {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
        {d : Client M Word Word Word A},
        Stream.Simulates S W z c d → ∀ (x : Fin M) (k : ℕ) (w : ℕ → Bool)
          (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool),
          ∃ X I, Complete p x c d k w clock u X I (Codec.paddedField (cap z)) := by
  obtain ⟨cap,time,valid⟩ := public_width p
  refine ⟨cap,time,valid,?_⟩
  intro Q M z A c d sim x k w clock u
  obtain ⟨X,I,wit⟩ := Stream.witness p sim x k w clock u
  refine ⟨X,I,complete _ wit sim rfl (valid z) ?_⟩
  change 0 < cap z+1+bits z
  omega

end BeeKEMVariants.Dynamic.D1Wire.Paged
