module

public import Proofs.BeeKEM.Security.FrontierTraffic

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

def risk (m q : Nat → Nat) (d : Nat) : PublicEvent m := fun z k t ↦
  ¬ cold m q z k t ∧ ∃ i : Slot (q z), Screen.Accept k i.val t ∧
    Frontier.difficult (Varying.positive q z) d k i t

theorem risk_sub (m q : Nat → Nat) (d : Nat) :
    RealSub q (risk m q d) (exceptional m q d) := by
  rintro _ _ _ _ _ _ ⟨clear,i,hit,_,detail,_⟩
  exact ⟨clear,i,hit,detail⟩

theorem tail_risk (m q : Nat → Nat) (d₀ : 3 ≤ d) :
    RealSub q (tail m q d) (risk m q d) := by
  rintro z k pos _ t run ⟨⟨i,hit,bad⟩,no⟩
  refine ⟨no,i,hit,?_⟩
  rcases bad with ⟨_,bad⟩|⟨_,full,_,high⟩
  · exact Frontier.denied_nine run hit pos bad fun dark ↦ no ⟨i,hit,dark⟩
  exact Frontier.expensive_nine run hit d₀ full high

theorem nine_mass (W : Attention.Law m) (few : ∀ z, q z ≤ 8) :
    UniformSmall (mass q W (risk m q d)) := by
  apply empty_mass
  intro z k _ _
  have eq : risk m q d z k = fun _ ↦ False := by
    funext t
    apply propext
    exact iff_false_intro fun ⟨_,_,_,many,_⟩ ↦ Nat.not_succ_le_self 8 (many.trans (few z))
  rw [eq,(W z k).empty]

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

theorem flex_refined (ready : FlexFast T) (d₀ : 3 ≤ d) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
      ENNReal.ofReal |totalFlex hh S T z k -
        Many.flexGap hh S T (cold m q) z (clipped q z k)| ≤
      ε z + mass q (Many.flexWeights hh S T) (risk m q d) z k := by
  obtain ⟨ε,tiny,close⟩ := flex_difference (hh := hh) pm pq room ok (poly pq d) sec pr ready
  refine ⟨ε,tiny,fun z k pos ↦ ?_⟩
  have step := close z k pos
  simp only [magnitude,flex_split T d (clipped_pos q z pos) (clipped_le q z k),
    ← sub_sub] at step
  exact (Cutoff.plus step).trans (add_le_add le_rfl
    (Many.flex_weight hh S T (tail_risk m q d₀) pos))

theorem flex_distance (ready : FlexFast T) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.flexWeights hh S T) (risk m q d))) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (cold m q) z (clipped q z k)) :=
  distance (flex_refined pm pq room ok pr sec ready d₀) few

theorem flex_nine (ready : FlexFast T) (few : ∀ z, q z ≤ 8) :
    Residual.Close (totalFlex hh S T)
      (fun z k ↦ Many.flexGap hh S T (cold m q) z (clipped q z k)) :=
  flex_distance pm pq room ok pr sec ready le_rfl (nine_mass _ few)

include ph small in
theorem flex_iff (ready : FlexFast T) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.flexWeights hh S T) (risk m q d))) :
    FlexSecure hh S T ↔ UniformSmall (magnitude
      (fun z k ↦ Many.flexGap hh S T (cold m q) z (clipped q z k))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← (flex_distance pm pq room ok pr sec ready d₀ few).iff_small, ← Phase.Private.flex_eq]
  exact ⟨And.left,Transfer.Supported.flex_finish pm pq room ph small⟩

end

section
variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include sec out

theorem raw_refined (ready : RawFast q A) (d₀ : 3 ≤ d) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k →
      ENNReal.ofReal |totalRaw m q h hh S A z k -
        Many.rawGap hh S A q (cold m q) z (clipped q z k)| ≤
      ε z + mass q (Many.rawWeights hh S A q) (risk m q d) z k := by
  obtain ⟨ε,tiny,close⟩ := raw_difference (hh := hh) pm pq room ok (poly pq d) sec out pr ready
  refine ⟨ε,tiny,fun z k pos ↦ ?_⟩
  have step := close z k pos
  simp only [magnitude,raw_split A d (clipped_pos q z pos) (clipped_le q z k),
    ← sub_sub] at step
  exact (Cutoff.plus step).trans (add_le_add le_rfl
    (Many.raw_weight hh S A q (tail_risk m q d₀) pos))

theorem raw_distance (ready : RawFast q A) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.rawWeights hh S A q) (risk m q d))) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (cold m q) z (clipped q z k)) :=
  distance (raw_refined pm pq room ok pr sec out ready d₀) few

theorem raw_nine (ready : RawFast q A) (few : ∀ z, q z ≤ 8) :
    Residual.Close (totalRaw m q h hh S A)
      (fun z k ↦ Many.rawGap hh S A q (cold m q) z (clipped q z k)) :=
  raw_distance pm pq room ok pr sec out ready le_rfl (nine_mass _ few)

include ph small in
theorem raw_iff (ready : RawFast q A) (d₀ : 3 ≤ d)
    (few : UniformSmall (mass q (Many.rawWeights hh S A q) (risk m q d))) :
    RawSecure hh S A q ↔ UniformSmall (magnitude
      (fun z k ↦ Many.rawGap hh S A q (cold m q) z (clipped q z k))) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [← (raw_distance pm pq room ok pr sec out ready d₀ few).iff_small, ← Phase.Private.raw_eq]
  exact ⟨And.left,Transfer.Supported.raw_finish pm pq room ph small⟩

end

end FrontierBound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
