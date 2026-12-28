module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalWaveForm

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home

open IdealSecret Wide Wide.Select MeasureTheory Oracle
open Lottery (RawPolicy FlexPolicy)
open Wide.Select.Meter (Actor)

variable {P : Nat → Suite} {bits m q u : Nat → Nat} {σ : Nat → Type}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (A : Setup P bits) (pm : PolyBound m) (pq : PolyBound q)

namespace Wave

def plain (A : Setup P bits) (C : Actor.Original P bits m σ) : RawPolicy P bits m σ where
  unit := fun _ ↦ 1
  poly := PolyBound.const 1
  base a b c := a = A.e ∧ b = A.fill ∧ c = A.pad
  player D := D = C

def tagged (A : Setup P bits) (C : Actor.DerivedCode P bits m q σ) : FlexPolicy P bits m q σ where
  unit := fun _ ↦ 1
  poly := PolyBound.const 1
  base a b c := a = A.enc ∧ b = A.fill ∧ c = A.pad
  player D := D = C

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (ok : A.Fast) (correct : Negligible A.error)
include ok correct

theorem raw_main (C : Actor.Original P bits m σ) (cost : Actor.RawPrice q u C) (pu : PolyBound u)
    (pass : Waves (q := q) (Varying.positive q) A.K A.e (fun _ ↦ Data.unchanged)
      (fun z _ ↦ Actor.originals q C z))
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Original.sharedClass A.T (rawTests A pm pq (plain A C)))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Original.encryptionClass A.T (rawTests A pm pq (plain A C))))
    (out : RandomBits.Unary.Root A.S A.T q A.e (RandomBits.Original.publicClass A.T
      (rawTests A pm pq (plain A C)))) :
    RawResult A q (Actor.originals q C) :=
  raw_of_split A pm pq ok correct hk se out ⟨rfl,rfl,rfl⟩ ⟨C,⟨rfl,u,pu,cost⟩,rfl⟩
    (pass.split fun z _ ↦ Actor.originals_limit q C z)

theorem flex_main (C : Actor.DerivedCode P bits m q σ)
    (cost : Actor.FlexPrice u C) (pu : PolyBound u)
    (pass : Waves (Varying.positive q) A.K A.e
      (fun z ↦ Derived.transform (A.enc z) (A.decode z)) (Actor.tagged C))
    (hk : RandomBits.Unary.HKR A.S A.T q (RandomBits.RoundTrip.includeTest A.T A.e
      (RandomBits.Tagged.sharedClass A.T (flexTests A pm pq (tagged A C)))))
    (se : RandomBits.Unary.CPA A.S A.T q (Atomic.length P bits)
      (RandomBits.Tagged.encryptionClass A.T (flexTests A pm pq (tagged A C)))) :
    FlexResult A (Actor.tagged C) :=
  flex_of_split A pm pq ok correct hk se ⟨rfl,rfl,rfl⟩ ⟨C,⟨rfl,u,pu,cost⟩,rfl⟩
    (pass.split (Actor.tagged_limit C))

end Wave

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
