module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingCircleBridge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle

open IdealSecret Wide Wide.Select MeasureTheory Oracle
open Varying (height)

variable {P : Nat → Suite} {m n r d : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P (width n)) (pm : PolyBound m) (pr : PolyBound r) (pd : PolyBound d)
    (ok : A.Fast) (correct : Negligible A.error)
include ok correct

local notation "Q" => queries m r d
local notation "H" => height (queries m r d)
local notation "positiveH" => Varying.positive (queries m r d)

theorem raw_main
    (hk : RandomBits.Unary.HKR A.S A.T (queries m r d) (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (rawTests A (poly_seats pm) (poly pm pr pd)))))
    (se : RandomBits.Unary.CPA A.S A.T (queries m r d) (Atomic.length P (width n))
      (RandomBits.Original.encryptionClass A.T (rawTests A (poly_seats pm) (poly pm pr pd))))
    (out : RandomBits.Unary.Root A.S A.T (queries m r d) A.e (RandomBits.Original.publicClass A.T
      (rawTests A (poly_seats pm) (poly pm pr pd)))) :
    let X := plain (m := m) P n r d (fun _ ↦ none)
    UniformSmall (Wide.advantage (seats m) Q H positiveH A.K A.e A.S X) ∧
      Wide.Reliable (seats m) Q H positiveH A.K A.e A.S X ∧
      UniformSmall (Growth.rawExcess (seats m) Q H positiveH A.K A.e A.S X) ∧
      Frequent A m r d (fun _ ↦ Data.unchanged) := by
  have all := fun c : Marks m ↦ raw_of_cover (B := 0) (X := plain P n r d c)
    A (poly_seats pm) (poly pm pr pd) ok correct hk se out
    ⟨_,raw_allowed A pm pr pd c,(direct_fits P n r d c).value⟩ (cover_plain c)
  obtain ⟨ki,h,le⟩ := all (fun _ ↦ none)
  exact ⟨ki,h,le,raw_frequent A m r d (fun c ↦ (all c).1)⟩

theorem flex_main
    (hk : RandomBits.Unary.HKR A.S A.T (queries m r d) (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flexTests A (poly_seats pm) (poly pm pr pd)))))
    (se : RandomBits.Unary.CPA A.S A.T (queries m r d) (Atomic.length P (width n))
      (RandomBits.Tagged.encryptionClass A.T (flexTests A (poly_seats pm) (poly pm pr pd)))) :
    let X := derived (m := m) P n r d (fun _ ↦ none)
    UniformSmall (Derived.advantage (seats m) Q H positiveH A.K A.e A.S X A.enc A.decode) ∧
      Derived.Reliable (seats m) Q H positiveH A.K A.e A.S X A.enc A.decode ∧
      UniformSmall (Growth.flexExcess (seats m) Q H positiveH A.K A.e A.S X A.enc A.decode) ∧
      Frequent A m r d (fun z ↦ Derived.transform (A.enc z) (A.decode z)) := by
  have all := fun c : Marks m ↦ flex_of_cover (B := 0) (X := derived P n r d c)
    A (poly_seats pm) (poly pm pr pd) ok correct hk se
    ⟨_,flex_allowed A pm pr pd c,(tags_fits P n r d c).value⟩ (cover c)
  obtain ⟨ki,h,le⟩ := all (fun _ ↦ none)
  exact ⟨ki,h,le,flex_frequent A m r d (fun c ↦ (all c).1)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Circle
