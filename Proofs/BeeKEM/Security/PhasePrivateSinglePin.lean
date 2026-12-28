module

public import Proofs.BeeKEM.Security.PhasePrivateSingleLaw
public import Proofs.BeeKEM.Security.PhasePrivateBinaryAdvice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

variable {P : Nat → Suite} {bits m q h r N : Nat → Nat} {σ : Nat → Type}

variable (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

open Learning.BatchFit.Prune (mean_abs_le)
open Lottery.Retry (mean_const)
open Residual (rawTotal flexTotal)

variable (s : Nat → Nat)

def pin {X : Nat → Type} (B : DrawCode r X) (j : ∀ z, Fin (count r z)) : DrawCode s X :=
  fun z _ ↦ let c := B z (j z)
            ⟨c.value, c.steps + r z + 3⟩

theorem pin_fix {X : Nat → Type} (B : DrawCode r X) (j : ∀ z, Fin (count r z)) (i z : Nat) :
    fix (pin s B j) i z = fix B (j z).val z := by
  rw [fix_eq]
  rfl

theorem pin_fast {X : Nat → Type} {B : DrawCode r X} (j : ∀ z, Fin (count r z))
    (pr : PolyBound r) (cost : Private.Fast B) : Private.Fast (pin s B j) := by
  obtain ⟨p,pp,fee⟩ := cost
  exact ⟨_,(pp.add pr).add (PolyBound.const 3),fun z _ ↦
    Nat.add_le_add_right (Nat.add_le_add_right (fee z (j z)) _) _⟩

theorem pin_raw (j : ∀ z, Fin (count r z)) (pr : PolyBound r) (cost : RawFast q A) :
    RawFast q (pin s A j) := by
  obtain ⟨p,pp,fee⟩ := cost.2
  exact ⟨pin_fast s j pr cost.1,p,pp,fun z _ ↦ fee z _⟩

theorem pin_flex (j : ∀ z, Fin (count r z)) (pr : PolyBound r) (cost : FlexFast T) :
    FlexFast (pin s T j) := by
  obtain ⟨p,pp,fee⟩ := cost.2
  exact ⟨pin_fast s j pr cost.1,p,pp,fun z _ ↦ fee z _⟩

theorem pin_once_raw (j : ∀ z, Fin (count r z)) (one : RawOnce q A) :
    RawOnce q (pin s A j) := by
  intro z i
  unfold rawPlayer Actor.originals
  rw [pin_fix]
  exact one _ _

theorem pin_once_flex (j : ∀ z, Fin (count r z)) (one : FlexOnce T) :
    FlexOnce (pin s T j) := by
  intro z i tags
  unfold flexPlayer Actor.tagged
  rw [pin_fix]
  exact one _ _ _

theorem pick {n : Nat} (hn : 0 < n) (f : Fin n → ℝ) :
    ∃ j, |mean f| ≤ |f j| := by
  obtain ⟨j,_,top⟩ := Finset.exists_max_image Finset.univ (fun j ↦ |f j|)
    ⟨⟨0,hn⟩, Finset.mem_univ _⟩
  exact ⟨j,(mean_abs_le (b := fun _ ↦ |f j|) fun i ↦ top i (Finset.mem_univ i)).trans_eq
    (mean_const hn _)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (S : Setup P bits) (hh : ∀ z, 0 < h z)

theorem pin_raw_total (q : Nat → Nat) (j : ∀ z, Fin (count r z)) (z k : Nat) :
    totalRaw m q h hh S (pin s A j) z k =
      rawTotal m q h hh S.K S.e S.S (rawPlayer q A (j z).val) z k := by
  unfold totalRaw Randomize.avg rawTotal rawPlayer Actor.originals
  simp only [pin_fix,mean_const (positive s z)]

theorem pin_flex_total (j : ∀ z, Fin (count r z)) (z k : Nat) :
    totalFlex hh S (pin s T j) z k =
      flexTotal hh S.K S.e S.S (flexPlayer T (j z).val) S.enc S.decode z k := by
  unfold totalFlex Randomize.avg flexTotal flexPlayer Actor.tagged
  simp only [pin_fix,mean_const (positive s z)]

variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem pin_raw_ki (q t : Nat → Nat) :
    ∃ j, ∀ z, rawKI S hh A q z (t z) ≤ rawKI S hh (pin s A j) q z (t z) := by
  choose j le using fun z ↦ pick (positive r z)
    (fun i ↦ rawTotal m q h hh S.K S.e S.S (rawPlayer q A i.val) z (t z))
  refine ⟨j,fun z ↦ ?_⟩
  rw [raw_eq,raw_eq,magnitude,magnitude,pin_raw_total]
  exact ENNReal.ofReal_le_ofReal (le z)

theorem pin_flex_ki (t : Nat → Nat) :
    ∃ j, ∀ z, flexKI S hh T z (t z) ≤ flexKI S hh (pin s T j) z (t z) := by
  choose j le using fun z ↦ pick (positive r z)
    (fun i ↦ flexTotal hh S.K S.e S.S (flexPlayer T i.val) S.enc S.decode z (t z))
  refine ⟨j,fun z ↦ ?_⟩
  rw [flex_eq,flex_eq,magnitude,magnitude,pin_flex_total]
  exact ENNReal.ofReal_le_ofReal (le z)

end Proofs.BeeKEM.Security.Live.Phase.Private.Single
