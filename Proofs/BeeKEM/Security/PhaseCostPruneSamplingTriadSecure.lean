module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingTriadVolume

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad

open IdealSecret Wide MeasureTheory Oracle
open Varying (height)

variable {P : Nat → Suite} {n r d : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (A : Setup P (width n)) (pr : PolyBound r) (pd : PolyBound d)
    (ok : A.Fast) (correct : Negligible A.error)

include ok correct

theorem raw_main
    (hk : RandomBits.Unary.HKR A.S A.T (queries r d)
      (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Original.sharedClass A.T
        (Roster.rawTests A 2 (poly pr pd)))))
    (se : RandomBits.Unary.CPA A.S A.T (queries r d) (Atomic.length P (width n))
      (RandomBits.Original.encryptionClass A.T (Roster.rawTests A 2 (poly pr pd))))
    (out : RandomBits.Unary.Root A.S A.T (queries r d) A.e
      (RandomBits.Original.publicClass A.T (Roster.rawTests A 2 (poly pr pd)))) :
    let L := original A r d
    let X := plain P n r d none
    L.experiment.Indistinguishable X ∧ (L.runs X).Correct L.experiment.law ∧
      UniformSmall (L.experiment.excess X) ∧ Frequent L.experiment X r d := by
  obtain ⟨secure,safe⟩ := Roster.raw_secure A 2 (poly pr pd) ok correct hk se out
  have ki := fun c ↦ secure _ (raw_class A pr pd c)
  obtain ⟨sound,low⟩ := safe _ (raw_class A pr pd none)
  exact ⟨ki none,sound,low,frequent (A := plain P n r d) (plain_observed A r d)
    (fun b ↦ ki (some b))⟩

theorem flex_main
    (hk : RandomBits.Unary.HKR A.S A.T (queries r d)
      (RandomBits.RoundTrip.includeTest A.T A.e (RandomBits.Tagged.sharedClass A.T
        (Roster.flexTests A 2 (poly pr pd)))))
    (se : RandomBits.Unary.CPA A.S A.T (queries r d) (Atomic.length P (width n))
      (RandomBits.Tagged.encryptionClass A.T (Roster.flexTests A 2 (poly pr pd)))) :
    let L := exposed A r d
    let X := derived P n r d none
    let Q := queries r d
    L.Indistinguishable X ∧
      (Derived.executions 2 Q (height Q) (Varying.positive Q) A.K A.e A.enc A.decode X).Correct L.law ∧
      UniformSmall (L.excess X) ∧ Frequent L X r d := by
  obtain ⟨secure,safe⟩ := Roster.flex_secure A 2 (poly pr pd) ok correct hk se
  have ki := fun c ↦ secure _ (flex_class A pr pd c)
  obtain ⟨sound,low⟩ := safe _ (flex_class A pr pd none)
  exact ⟨ki none,sound,low,frequent (A := derived P n r d) (derived_observed A r d)
    (fun b ↦ ki (some b))⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Triad
