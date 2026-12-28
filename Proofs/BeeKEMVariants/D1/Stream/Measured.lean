module

public import Proofs.BeeKEMVariants.D1.Stream.Report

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

def mainPacket (cap : ℕ) (group : Word) (tags : Tags M) (i : Fin Q) :=
  ((primary p d x k w clock u (padded id cap) group tags i).map Work.value).getD []

structure Measured (cap : ℕ) : Prop extends Physical p x c d k w clock u X I cap where
  pages : Paged.Complete p x c d k w clock u X I (Codec.paddedField cap)
  record : let tr := Play.actual z x c X k (Play.threshold Q M false) I
    ∀ group main aux,
      Charge.Report p d x k w clock u tr X (Codec.paddedField cap) group main aux
        (mainPacket p x d k w clock u cap group main)
  exact : let tr := Play.actual z x c X k (Play.threshold Q M false) I
    ∀ group main aux (packets : Fin Q → Word),
      (∀ j e, tr.Posted j e → (primary p d x k w clock u (padded id cap) group main j).map Work.value = some (packets j)) →
      Charge.Report p d x k w clock u tr X (Codec.paddedField cap) group main aux packets

variable {p x c d k w clock u X I}

theorem measured {cap : ℕ}
    (valid : ∀ v : Seed S z, (W.pk z (generate S z v).1).length ≤ cap)
    (sim : Simulates S W z c d) (ph : Physical p x c d k w clock u X I cap) :
    Measured p x c d k w clock u X I cap := by
  have pos : 0 < (padded id cap).width + bits z := by change 0 < cap+1+bits z; omega
  refine ⟨ph,Paged.complete (Codec.paddedField cap) ph.toWitness sim rfl valid pos,?_,?_⟩
  · intro tr group main aux
    apply Charge.Handling.report
    apply Charge.handling group main aux _ sim ph valid
    intro i e pub
    obtain ⟨o,someOut,_⟩ := ph.published pub group main
    rw [mainPacket,someOut]
    rfl
  intro tr group main aux packets agree
  exact (Charge.handling group main aux packets sim ph valid agree).report
end BeeKEMVariants.Dynamic.Stream
end
