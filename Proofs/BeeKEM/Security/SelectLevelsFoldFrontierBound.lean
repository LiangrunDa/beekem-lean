module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierSplit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)
open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Private.Window
open Attention (mass)
open Transfer.Supported.UniformTests.Certificates.Local
open Transfer.Supported.Typical.Balance

namespace FrontierBound

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open ByRequest.Static

variable (pr : PolyBound r) (ph : PolyBound h) (small : Negligible S.honestError)
include pm pq room ok pr

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include sec

theorem flex_bound (ready : FlexFast T) (d₀ : 3 ≤ d) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
      ENNReal.ofReal |totalFlex hh S T z k -
        Many.flexGap hh S T (cold m q) z (clipped q z k)| ≤
      ε z + mass q (Many.flexWeights hh S T) (exceptional m q d) z k := by
  obtain ⟨ε,tiny,close⟩ := flex_difference (hh := hh) pm pq room ok (poly pq d) sec pr ready
  refine ⟨ε,tiny,fun z k pos ↦ ?_⟩
  have step := close z k pos
  simp only [magnitude,flex_split T d (clipped_pos q z pos) (clipped_le q z k),
    ← sub_sub] at step
  exact (Cutoff.plus step).trans (add_le_add le_rfl
    (Many.flex_weight hh S T (tail_sub m q d₀) pos))

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_bound (ready : RawFast q A) (d₀ : 3 ≤ d) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
      ENNReal.ofReal |totalRaw m q h hh S A z k -
        Many.rawGap hh S A q (cold m q) z (clipped q z k)| ≤
      ε z + mass q (Many.rawWeights hh S A q) (exceptional m q d) z k := by
  obtain ⟨ε,tiny,close⟩ := raw_difference (hh := hh) pm pq room ok (poly pq d) sec out pr ready
  refine ⟨ε,tiny,fun z k pos ↦ ?_⟩
  have step := close z k pos
  simp only [magnitude,raw_split A d (clipped_pos q z pos) (clipped_le q z k),
    ← sub_sub] at step
  exact (Cutoff.plus step).trans (add_le_add le_rfl
    (Many.raw_weight hh S A q (tail_sub m q d₀) pos))

end

end FrontierBound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
