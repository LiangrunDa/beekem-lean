module

public import Proofs.BeeKEM.Security.VisibleRouteExtensions

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Agreement
open Phase.Private
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T B : Tagged P bits m q σ r} {A C : Phase.Private.Original P bits m σ r}

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

variable {hh S}

open Lottery.Retry (mean)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

theorem TaggedExtension.total (ext : TaggedExtension hh S T B) :
    totalFlex hh S B = totalFlex hh S T := by
  funext z k
  unfold totalFlex Phase.Randomize.avg
  apply congrArg mean
  funext i
  apply congrArg diff
  funext bit
  apply congrArg (Measure.real (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))))
  ext ω
  have eq := (ext z ⟨i.val % _,Nat.mod_lt i.val (Phase.Private.positive r z)⟩
    (Derived.tags ω.1)).run (Derived.transform (S.enc z) (S.decode z)) (q z+1)
      k ω (fun _ ↦ bit)
  exact iff_of_eq (congrArg (Game.Accept k true) eq)

theorem OriginalExtension.total (ext : OriginalExtension hh S q A C) :
    totalRaw m q h hh S C = totalRaw m q h hh S A := by
  funext z k
  unfold totalRaw Phase.Randomize.avg
  apply congrArg mean
  funext i
  apply congrArg diff
  funext bit
  apply congrArg (Measure.real (law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))))
  ext ω
  have eq := (ext z ⟨i.val % _,Nat.mod_lt i.val (Phase.Private.positive r z)⟩).run
    Data.unchanged (q z+1) k ω (fun _ ↦ bit)
  rw [Data.original] at eq
  exact iff_of_eq (congrArg (Game.Accept k true) eq)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem TaggedExtension.ki (ext : TaggedExtension hh S T B) : flexKI S hh B = flexKI S hh T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,Phase.Private.flex_eq,ext.total]

theorem OriginalExtension.ki (ext : OriginalExtension hh S q A C) :
    rawKI S hh C q = rawKI S hh A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,Phase.Private.raw_eq,ext.total]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent
