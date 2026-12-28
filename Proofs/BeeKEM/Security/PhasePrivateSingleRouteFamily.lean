module

public import Proofs.BeeKEM.Security.PhasePrivateSingleRouteRate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route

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

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ X I : Nat → Type}

abbrev Plans (P : Nat → Suite) (bits m : Nat → Nat) (X I : Nat → Type) :=
  ∀ z, Plan (User (m z)) (Controller.Reply (bits z) (Reply (User (m z)) (P z))) (X z) (I z)

variable (F : Plans P bits m X I)

def RawLocked (d : ∀ z, I z) (q : Nat → Nat) (A : Original P bits m σ r) :=
  ∀ z i, (F z).Locked (d z) (rawPlayer q A i z)

def FlexLocked (d : ∀ z, I z) (T : Tagged P bits m q σ r) :=
  ∀ z i t, (F z).Locked (d z) (flexPlayer T i z t)

variable (A : Original P bits m σ r) (T : Tagged P bits m q σ r)
    (d : ∀ z, I z)

theorem raw_cut {τ : Nat → Type} {B : Original P bits m τ r}
    (cut : RawCut A q B) (keep : RawLocked F d q A) : RawLocked F d q B :=
  fun z i y ↦ (F z).cut_kept (d z) (cut z i y) (keep z i y)

theorem flex_cut {τ : Nat → Type} {B : Tagged P bits m q τ r}
    (cut : FlexCut T B) (keep : FlexLocked F d T) : FlexLocked F d B :=
  fun z i t y ↦ (F z).cut_kept (d z) (cut z i t y) (keep z i t y)

variable [∀ z, DecidableEq (I z)]

def policies : Policies P bits m X := fun z ↦ (F z).policy (d z)

def raw (q : Nat → Nat) (B : Original P bits m σ r) :=
  rawGuard (policies F d) B q false

def flex (B : Tagged P bits m q σ r) :=
  flexGuard (policies F d) B false

theorem raw_player (q : Nat → Nat) (i z : Nat) :
    rawPlayer q (raw F d q A) i z = (F z).trim (d z) (rawPlayer q A i z) :=
  (policies F d z).realizes false (fix A i z) _

theorem flex_player (i z : Nat) (t : Wide.Slot (q z) → (P z).PK) :
    flexPlayer (flex F d T) i z t = (F z).trim (d z) (flexPlayer T i z t) :=
  (policies F d z).realizes false ((fix T i z) t).value _

theorem raw_locked (q : Nat → Nat) :
    RawLocked F d q (raw F d q A) := by
  intro z i
  rw [raw_player]
  exact (F z).locked _ _

theorem flex_locked : FlexLocked F d (flex F d T) := by
  intro z i t
  rw [flex_player]
  exact (F z).locked _ _

theorem raw_once (one : RawOnce q A) : RawOnce q (raw F d q A) := by
  intro z i
  rw [raw_player]
  exact (F z).once _ (one z i)

theorem flex_once (one : FlexOnce T) : FlexOnce (flex F d T) := by
  intro z i t
  rw [flex_player]
  exact (F z).once _ (one z i t)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (S : Setup P bits) (hh : ∀ z, 0 < h z)

noncomputable def partRaw (q : Nat → Nat) (z k : Nat) (i : I z) : ℝ :=
  mean fun j : Fin (count r z) ↦ diff (Plain.rate (q := q z) (hh z) (S.K z)
    (S.e z) (S.S z) ((F z).trim i (rawPlayer q A j.val z)) k)

noncomputable def partFlex (z k : Nat) (i : I z) : ℝ :=
  mean fun j : Fin (count r z) ↦ diff (Derived.rate (hh z) (S.K z)
    (S.e z) (S.enc z) (S.decode z) (S.S z)
    (fun t ↦ (F z).trim i (flexPlayer T j.val z t)) k)

theorem raw_part (q : Nat → Nat) (z k : Nat) :
    totalRaw m q h hh S (raw F d q A) z k = partRaw F A S hh q z k (d z) := by
  simp only [totalRaw,Randomize.avg,Residual.rawTotal,raw_player,partRaw]

theorem flex_part (z k : Nat) :
    totalFlex hh S (flex F d T) z k = partFlex F T S hh z k (d z) := by
  simp only [totalFlex,Randomize.avg,Residual.flexTotal,funext (flex_player F T d _ _),partFlex]

variable [∀ z, Fintype (I z)]
variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_sum (one : RawOnce q A) (z k : Nat) :
    totalRaw m q h hh S A z k = ∑ i, partRaw F A S hh q z k i := by
  simp only [totalRaw,Randomize.avg,Residual.rawTotal,partRaw]
  have eq (j : Fin (count r z)) := (F z).raw_rate (hh z) (S.K z) (S.e z) (S.S z) k
    _ (one z j.val) (q z)
  simp only [mean,eq,← Finset.sum_div]
  rw [Finset.sum_comm]

theorem flex_sum (one : FlexOnce T) (z k : Nat) :
    totalFlex hh S T z k = ∑ i, partFlex F T S hh z k i := by
  simp only [totalFlex,Randomize.avg,Residual.flexTotal,partFlex]
  have eq (j : Fin (count r z)) := (F z).flex_rate (hh z) (S.K z) (S.e z) (S.S z) k
    _ (one z j.val) (S.enc z) (S.decode z)
  simp only [mean,eq,← Finset.sum_div]
  rw [Finset.sum_comm]

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Route
