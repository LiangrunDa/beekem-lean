module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierBound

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

variable {W : Attention.Law m}

theorem empty_mass {e : PublicEvent m} (no : ∀ z k, 1 ≤ k → k ≤ q z+2 →
    (W z k).value (e z k) = 0) : UniformSmall (mass q W e) :=
  ⟨fun _ ↦ 0,fun _ ↦ ⟨0,fun _ _ ↦ by simp⟩,
    fun z k pos ↦ (no z _ (clipped_pos q z pos) (clipped_le q z k)).le⟩

theorem short_mass (W : Attention.Law m) (few : ∀ z, q z ≤ 6) :
    UniformSmall (mass q W (exceptional m q 3)) := by
  apply empty_mass
  intro z k _ _
  have eq : exceptional m q 3 z k = fun _ ↦ False :=
    funext fun _ ↦ propext (iff_false_intro (short (few z)))
  rw [eq,(W z k).empty]

theorem distance {x y : Amount} {e : PublicEvent m}
    (le : ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
      ENNReal.ofReal |x z k - y z k| ≤ ε z + mass q W e z k)
    (low : UniformSmall (mass q W e)) : Residual.Close x y := by
  obtain ⟨ε,tiny,bound⟩ := le
  have small : UniformSmall (fun z _ ↦ ε z) := ⟨ε,tiny,fun _ _ _ ↦ le_rfl⟩
  exact (small.add low).mono bound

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

theorem flex_close (ready : FlexFast T) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.flexWeights hh S T) (exceptional m q d))) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (cold m q) z (clipped q z k)) :=
  distance (flex_bound pm pq room ok pr sec ready d₀) few

theorem flex_seven (ready : FlexFast T) (few : ∀ z, q z ≤ 6) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (cold m q) z (clipped q z k)) :=
  flex_close pm pq room ok pr sec ready le_rfl (short_mass _ few)

include ph small in
theorem flex_secure (ready : FlexFast T) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.flexWeights hh S T) (exceptional m q d)))
    (clear : UniformSmall (mass q (Many.flexWeights hh S T) (cold m q))) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Transfer.Supported.flex_finish pm pq room ph small
  rw [Phase.Private.flex_eq]
  apply (flex_close pm pq room ok pr sec ready d₀ few).transfer
  exact clear.mono fun z k _ ↦ Many.flex_le hh S T (cold m q) z (clipped q z k)

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_close (ready : RawFast q A) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.rawWeights hh S A q) (exceptional m q d))) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (cold m q) z (clipped q z k)) :=
  distance (raw_bound pm pq room ok pr sec out ready d₀) few

theorem raw_seven (ready : RawFast q A) (few : ∀ z, q z ≤ 6) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (cold m q) z (clipped q z k)) :=
  raw_close pm pq room ok pr sec out ready le_rfl (short_mass _ few)

include ph small in
theorem raw_secure (ready : RawFast q A) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.rawWeights hh S A q) (exceptional m q d)))
    (clear : UniformSmall (mass q (Many.rawWeights hh S A q) (cold m q))) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply Transfer.Supported.raw_finish pm pq room ph small
  rw [Phase.Private.raw_eq]
  apply (raw_close pm pq room ok pr sec out ready d₀ few).transfer
  exact clear.mono fun z k _ ↦ Many.raw_le hh S A q (cold m q) z (clipped q z k)

end

end FrontierBound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
