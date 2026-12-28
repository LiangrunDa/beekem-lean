module

public import Proofs.BeeKEM.Security.PhasePrivateSingleMain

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

open Binary.Universal (freeze freeze_raw freeze_flex)

section Cut

variable {U R X : Type}

inductive Cut : Strategy U R → Strategy U R → Prop
  | stop (a) (b : Bool) : Cut a (.stop b)
  | ask {r : Request U} {f g : R → Strategy U R} (next : ∀ y, Cut (f y) (g y)) :
      Cut (.ask r f) (.ask r g)

theorem Cut.within {a b : Strategy U R} {c : Nat} (sub : Cut a b) (ok : Within a c) :
    Within b c := by
  induction sub generalizing c with
  | stop => trivial
  | ask _ ih =>
    rw [Within] at ok ⊢
    exact ⟨ok.1, fun y ↦ ih y (ok.2 y)⟩

theorem cut_vote (F : Live.Monitor.Policy U R X) (v : X) (b : Bool) (a : Strategy U R) :
    Cut a (Binary.decideAs b (F.guard false v a)) := by
  induction a generalizing v with
  | stop => exact .stop _ _
  | ask r next ih =>
    rw [Live.Monitor.Policy.guard]
    split
    · rw [Binary.decideAs]
      exact .ask (fun y ↦ ih y _)
    · exact .stop _ _

end Cut

def RawCut {τ : Nat → Type} (q : Nat → Nat) (B : Original P bits m τ r) :=
  ∀ z i y, Cut (rawPlayer q A i z y) (rawPlayer q B i z y)

def FlexCut {τ : Nat → Type} (B : Tagged P bits m q τ r) :=
  ∀ z i t y, Cut (flexPlayer T i z t y) (flexPlayer B i z t y)

theorem RawCut.once {τ : Nat → Type} {A : Original P bits m σ r} {B : Original P bits m τ r}
    (cut : RawCut A q B) (one : RawOnce q A) : RawOnce q B :=
  fun z i y ↦ (cut z i y).within (one z i y)

theorem FlexCut.once {τ : Nat → Type} {T : Tagged P bits m q σ r} {B : Tagged P bits m q τ r}
    (cut : FlexCut T B) (one : FlexOnce T) : FlexOnce B :=
  fun z i t y ↦ (cut z i t y).within (one z i t y)

theorem freeze_raw_player (q t : Nat → Nat) (B : Nat → Original P bits m σ r) (i z : Nat) :
    rawPlayer q (freeze q t B) i z = rawPlayer q (B (clipped q z (t z))) i z := rfl

theorem freeze_flex_player (t : Nat → Nat) (B : Nat → Tagged P bits m q σ r) (i z : Nat) :
    flexPlayer (freeze q t B) i z = flexPlayer (B (clipped q z (t z))) i z := rfl

theorem cut_only {P : Suite} {n m : Nat} (a : Wide.Player P n m) (d : Nat) (b : Bool) (y) :
    Cut (a y) (Binary.vote b (Agreement.Observe.Windows.Only.player d a) y) :=
  cut_vote (Agreement.Observe.Windows.Only.policy (m := m) d) _ b _

theorem raw_cut (q : Nat → Nat) (b : Bool) (t : Nat → Nat) :
    RawCut A q (freeze q t (Binary.raw b q A)) := by
  intro z i y
  rw [freeze_raw_player,Binary.fixed_raw]
  exact cut_only _ _ _ _

theorem flex_cut (b : Bool) (t : Nat → Nat) :
    FlexCut T (freeze q t (Binary.flex b T)) := by
  intro z i tag y
  rw [freeze_flex_player,Binary.fixed_flex]
  exact cut_only _ _ _ _

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)

theorem raw_select (q : Nat → Nat) (B : Nat → Original P bits m σ r)
    (ok : ∀ t, UniformSmall (rawExcess S hh (freeze q t B) q)) :
    UniformSmall (fun z k ↦ rawExcess S hh (B (clipped q z k)) q z k) := by
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  exact (ok t).schedule t ht

theorem flex_select (B : Nat → Tagged P bits m q σ r)
    (ok : ∀ t, UniformSmall (flexExcess S hh (freeze q t B))) :
    UniformSmall (fun z k ↦ flexExcess S hh (B (clipped q z k)) z k) := by
  apply UniformSmall.iff_schedules.mpr
  intro t ht
  exact (ok t).schedule t ht

variable [∀ z, Countable (P z).SK] [∀ z, Countable (P z).DK]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_vote (pq : PolyBound q) (active : RawFast q A)
    (win : ∀ {τ : Nat → Type} (B : Original P bits m τ r), RawFast q B →
      RawCut A q B → UniformSmall (rawExcess S hh B q)) :
    UniformSmall (rawKI S hh A q) := by
  have good (b : Bool) := raw_select S hh q (Binary.raw b q A) fun t ↦
    win _ (freeze_raw t _ pq (Binary.raw_ready q b A pq active))
    (raw_cut A q b t)
  have both := (good true).add (good false)
  exact (both.add both).mono fun z k _ ↦ Binary.raw_votes S hh A q z k

theorem flex_vote (pq : PolyBound q) (active : FlexFast T)
    (win : ∀ {τ : Nat → Type} (B : Tagged P bits m q τ r), FlexFast B →
      FlexCut T B → UniformSmall (flexExcess S hh B)) :
    UniformSmall (flexKI S hh T) := by
  have good (b : Bool) := flex_select S hh (Binary.flex b T) fun t ↦
    win _ (freeze_flex t _ pq (Binary.flex_ready q b T pq active))
    (flex_cut T b t)
  have both := (good true).add (good false)
  exact (both.add both).mono fun z k _ ↦ Binary.flex_votes S hh T z k

end Proofs.BeeKEM.Security.Live.Phase.Private.Single
