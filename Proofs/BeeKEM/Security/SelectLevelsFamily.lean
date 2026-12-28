module

public import Proofs.BeeKEM.Security.SelectLevelsCompile
public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetMain
public import Proofs.BeeKEM.Security.FlexFamily
public import Proofs.BeeKEM.Security.RawFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

abbrev Plans (m q L : Nat → Nat) := ∀ z, Nat → Groups (m z) (q z) (L z)

def loss (L h : Nat → Nat) (d : Target.Selectors m q) (z : Nat) : Nat :=
  2 * (L z * ((d z).2.2.1.val+1)) * h z

theorem loss_le (d : Target.Selectors m q) (z : Nat) :
    loss L h d z ≤ 2 * (L z * (q z+1)) * h z :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (d z).2.2.1.isLt))

theorem loss_poly (pl : PolyBound L) (pq : PolyBound q) (ph : PolyBound h)
    (d : Target.Selectors m q) : PolyBound (loss L h d) := by
  obtain ⟨c, u, bound⟩ := ((PolyBound.const 2).mul (pl.mul (pq.add (PolyBound.const 1)))).mul ph
  exact ⟨c, u, fun z hz ↦ (loss_le d z).trans (bound z hz)⟩

theorem add_small {p r : Amount} (hp : UniformSmall (magnitude p))
    (hr : UniformSmall (magnitude r)) :
    UniformSmall (magnitude (fun z k ↦ p z k + r z k)) :=
  (hp.add hr).mono fun z k _ ↦
    (ENNReal.ofReal_le_ofReal (abs_add_le (p z k) (r z k))).trans ENNReal.ofReal_add_le

theorem scale_small {a : Nat → Nat} {p r : Amount} (pa : PolyBound a)
    (hr : UniformSmall (magnitude r))
    (exactRate : ∀ z k, 1 ≤ k → p z k = (a z : ℝ) * r z k) : UniformSmall (magnitude p) := by
  refine (hr.mul_poly pa).mono fun z k hk ↦ ?_
  simp only [magnitude, exactRate z k hk, abs_mul, Nat.abs_cast,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, le_refl]

theorem one_tape (u : Nat → Amount) (z k : Nat) :
    Phase.Randomize.avg (Phase.Private.count (fun _ ↦ 0)) u z k = u 0 z k := by
  change Lottery.Retry.mean (fun i : Fin 1 ↦ u i.val z k) = _
  simp only [Lottery.Retry.mean, Fin.sum_univ_one, Nat.cast_one, div_one, Fin.val_zero]

abbrev FlexCoins (P : Nat → Suite) (bits m q h : Nat → Nat) :=
  Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)

abbrev RawCoins (P : Nat → Suite) (bits m q h : Nat → Nat) :=
  Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)

abbrev RootTests (P : Nat → Suite) (bits m q h : Nat → Nat) :=
  Averaging.Programs (fun z ↦ Wave.PublicProgram (P z) (bits z)
    (Groups.RootTape (P z) (bits z) (m z) (q z) (h z)))

variable (G : Plans m q L) (hh : ∀ z, 0 < h z) (S : Setup P bits)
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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def FlexCover : Prop :=
  ∀ z k, 1 ≤ k → (G z k).Covers (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T 0 z) (d z).2.2.1 (S.S z)

def RawCover : Prop :=
  ∀ z k, 1 ≤ k → (G z k).Covers (hh z) (S.K z) (S.e z)
    Data.unchanged k (fun _ ↦ rawPlayer q A 0 z) (d z).2.2.1 (S.S z)

noncomputable def flexGames (m q h : Nat → Nat) (len : ∀ z, (P z).SK → Nat) :=
  Flex.batch (Plain.inputs m q h S.S bits) bits h (sizes m q h) len

noncomputable def rawGames (m q h : Nat → Nat) (len : ∀ z, (P z).SK → Nat) :=
  Raw.batch (Plain.inputs m q h S.S bits) bits h (sizes m q h) len

noncomputable def rootGame (m q h : Nat → Nat) (z : Nat) :=
  Wave.outputGame (S.S z).root (S.e z)
    (Raw.side (Plain.supply (S.S z) (bits z) (m z) (q z) (h z)) (bits z) (h z) (sizes m q h z))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
