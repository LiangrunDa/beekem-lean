module

public import Proofs.BeeKEM.PPT.Frontier.FocusQuant
public import Proofs.BeeKEM.PPT.Frontier.FocusRowsAudit

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open IdealSecret SingleChallenge Batch.Path
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

noncomputable def rawRisk (S : Setup P bits) (D : Phase.Private.Original P bits m σ r)
    (q : Nat → Nat) : Residual.Amount :=
  Focus.risk (q := q) (Varying.positive q) S (fun _ ↦ Data.unchanged) r (fun j z _ ↦ rawPlayer q D j z)

noncomputable def flexRisk (S : Setup P bits) (T : Tagged P bits m q σ r) : Residual.Amount :=
  Focus.risk (Varying.positive q) S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
    (flexPlayer T)

noncomputable def amplify (q : Nat → Nat) (f : Residual.Amount) : Nat → Nat → ℝ≥0∞ :=
  fun z k ↦ (half (q z) : ℝ≥0∞) * magnitude f z k

include b hk se

theorem FlexControl.focus_balance
    (ctrl : FlexControl (channel S W m) W (Single.flex T)) :
    Residual.Close (totalFlex (Varying.positive q) S T)
      (compensate q (flexRemainder (focusBook m q) S T)) := by
  obtain ⟨server,host⟩ := Host.flexible (focusInputs p) (focusBoxes b)
  have exec := ctrl.protocol channel_standard host (Inspect.flex_focus (focusInputs p) false)
  exact exec.focus b hk se (Inspect.focusRows_time p.size)

include ph room small in
theorem FlexControl.focus_bound
    (ctrl : FlexControl (channel S W m) W (Single.flex T)) :
    FlexBound hh S T (amplify q (flexRisk S T)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply flex_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  rw [Phase.Private.flex_eq]
  refine (up_to_of_close (ctrl.focus_balance b hk se)).mono fun z k _ ↦ ?_
  exact Focus.bound (hh := Varying.positive q) (S := S)
    (f := fun z ↦ Derived.transform (S.enc z) (S.decode z))
    (Focus.flex_stages T) (fun a j z ↦ Single.flex_once T a z j) z k

include ph room small in
theorem FlexControl.focus_absent
    (ctrl : FlexControl (channel S W m) W (Single.flex T))
    (ok : Focus.Absent (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) (fun a ↦ flexPlayer (Single.flex T a))) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  rw [Phase.Private.flex_eq]
  exact (ctrl.focus_balance b hk se).transfer (ok.small (fun a j z ↦ Single.flex_once T a z j) (focusWidth bits q r))

include out

theorem RawControl.focus_balance
    (ctrl : RawControl (channel S W m) q (Single.raw q D)) :
    Residual.Close (totalRaw m q (Varying.height q) (Varying.positive q) S D)
      (compensate q (rawRemainder (focusBook m q) S D)) := by
  obtain ⟨server,host⟩ := Host.raw (focusInputs p) (focusBoxes b)
  have exec := ctrl.protocol channel_standard host (Inspect.raw_focus (focusInputs p) false)
  exact exec.focus b hk se out (Inspect.focusRows_time p.size)

include ph room small in
theorem RawControl.focus_bound
    (ctrl : RawControl (channel S W m) q (Single.raw q D)) :
    RawBound hh S D q (amplify q (rawRisk S D q)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply raw_bound_of_ki (bounded p.size.members) (bounded p.size.queries) ph room small
  rw [Phase.Private.raw_eq]
  refine (up_to_of_close (ctrl.focus_balance b hk se out)).mono fun z k _ ↦ ?_
  exact Focus.bound (hh := Varying.positive q) (S := S) (f := fun _ ↦ Data.unchanged)
    (Focus.raw_stages (q := q) D) (fun a j z _ ↦ Single.raw_once D q a z j) z k

include ph room small in
theorem RawControl.focus_absent
    (ctrl : RawControl (channel S W m) q (Single.raw q D))
    (ok : Focus.Absent (q := q) (Varying.positive q) S (fun _ ↦ Data.unchanged)
      (fun a j z _ ↦ rawPlayer q (Single.raw q D a) j z)) :
    RawSecure hh S D q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _)
    (bounded p.size.members) (bounded p.size.queries) ph small
  rw [Phase.Private.raw_eq]
  exact (ctrl.focus_balance b hk se out).transfer
    (ok.small (fun a j z _ ↦ Single.raw_once D q a z j) (focusWidth bits q r))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
