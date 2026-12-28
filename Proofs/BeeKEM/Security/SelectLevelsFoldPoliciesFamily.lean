module

public import Proofs.BeeKEM.Security.SelectLevelsFoldProgramsLaw
public import Proofs.BeeKEM.Security.SelectLevelsBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

abbrev Work (m q L : Nat → Nat) := ∀ z, Nat → Online.Adaptive.Jobs (m z) (q z) (L z)

abbrev Judges (G : Work m q L) := ∀ z k, Online.Adaptive.Checks (G z k).toListing

def Efficient {G : Work m q L} (C : Judges G) :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → (C z k).Within (p z)

variable (G : Work m q L) (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (d : Target.Selectors m q) (T : Phase.Private.Tagged P bits m q σ (fun _ ↦ 0))
    (A : Phase.Private.Original P bits m σ (fun _ ↦ 0))

def flexKeys : Batch.NikePrograms P (FlexCoins P bits m q h) :=
  fun z k ↦ Trials.compile ((G z k).flexKeys (hh z) (S.enc z) (S.fill z) k
    (flexPlayer T 0 z) (S.pad z) (d z).2.2.1)

def flexCipher : Batch.SePrograms P (FlexCoins P bits m q h) :=
  fun z k ↦ Trials.compile ((G z k).flexCipher (hh z) (S.enc z) (S.fill z) k
    (flexPlayer T 0 z) (S.pad z) (d z).2.2.1)

theorem flex_admissible (len : ∀ z, (P z).SK → Nat)
    (pn : PolyBound (sizes m q h)) (fixed : ∀ z x y, len z x = len z y) :
    Batch.HKR.Admissible (flexKeys G hh S d T) ∧
      Batch.CPA.Admissible len (flexCipher G hh S d T) := by
  have ok := fun z k ↦ (G z k).flex_allows (hh z) (S.enc z) (S.fill z) k
    (flexPlayer T 0 z) (S.pad z) (d z).2.2.1 (len z) (fixed z)
  exact ⟨⟨fun z ↦ sizes m q h z+1, pn.add (PolyBound.const 1), fun z k _ ↦ (ok z k).1⟩,
    ⟨sizes m q h, pn, fun z k _ ↦ (ok z k).2⟩⟩

def rawKeys : Batch.NikePrograms P (RawCoins P bits m q h) :=
  fun z k ↦ Trials.compile ((G z k).rawKeys (hh z) (S.e z) (S.fill z) k
    (rawPlayer q A 0 z) (S.pad z) (d z).2.2.1)

def rawCipher : Batch.SePrograms P (RawCoins P bits m q h) :=
  fun z k ↦ Trials.compile ((G z k).rawCipher (hh z) (S.e z) (S.fill z) k
    (rawPlayer q A 0 z) (S.pad z) (d z).2.2.1)

def rawOutput : RootTests P bits m q h :=
  fun z k ↦ Trials.compile ((G z k).rawOutput (hh z) (S.e z) (S.fill z) k
    (rawPlayer q A 0 z) (S.pad z) (d z).2.2.1)

theorem raw_admissible (len : ∀ z, (P z).SK → Nat)
    (pn : PolyBound (sizes m q h)) (fixed : ∀ z x y, len z x = len z y) :
    Batch.HKR.Admissible (rawKeys G hh S d A) ∧
      Batch.CPA.Admissible len (rawCipher G hh S d A) := by
  have ok := fun z k ↦ (G z k).raw_allows (hh z) (S.e z) (S.fill z) k
    (rawPlayer q A 0 z) (S.pad z) (d z).2.2.1 (len z) (fixed z)
  exact ⟨⟨sizes m q h, pn, fun z k _ ↦ (ok z k).1⟩,
    ⟨sizes m q h, pn, fun z k _ ↦ (ok z k).2⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
