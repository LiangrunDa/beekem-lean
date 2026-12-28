module

public import Proofs.BeeKEM.Security.PhasePrivateBinaryZeroCounts

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Binary

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

open scoped ENNReal
open Residual (Amount Lower deficit magnitude)
open Window (UpTo Book RawReady FlexReady)
open Lottery.Retry (mean mean_const)
variable {L W s : Nat → Nat}

section Events

variable {U Ω Y R : Type} [MeasurableSpace Ω]
    (G : Game U Ω Y R) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Game.Player U R) (k : Nat)

theorem wins (b : Bool) (B : Game.Player U R) {E : Set Ω}
    (le : ∀ x ∈ E, Game.Accept k b (G.run B k (fun _ ↦ b) x)) :
    μ.real E ≤ G.success μ B k b := by
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro x h
  exact ⟨(le x h).1,.inr (le x h).2⟩

theorem from_votes (V : Bool → Game.Player U R)
    (meas : ∀ b, MeasurableSet {x | Game.Accept k true (G.run A k (fun _ ↦ b) x)})
    (event : ∀ v x w, Game.Accept k true (G.run (V v) k w x) ↔
      if v then Game.Accept k true (G.run A k w x) else ¬ Game.Accept k true (G.run A k w x))
    (flip : ∀ v x w, Game.Accept k false (G.run (V v) k w x) ↔
      Game.Accept k true (G.run (V (!v)) k w x)) :
    G.ki μ A k ≤ 2 * (max (G.advantage μ (V true) k) (G.advantage μ (V false) k) - 1/2) := by
  let E := fun b ↦ {x | Game.Accept k true (G.run A k (fun _ ↦ b) x)}
  have ar : μ.real (E true) ≤ G.success μ (V true) k true :=
    wins G μ k _ _ fun x h ↦ (event true x _).mpr h
  have ai : 1 - μ.real (E false) ≤ G.success μ (V true) k false := by
    rw [← probReal_compl_eq_one_sub (meas false)]
    exact wins G μ k _ _ fun x h ↦ (flip true x _).mpr ((event false x _).mpr h)
  have br : 1 - μ.real (E true) ≤ G.success μ (V false) k true := by
    rw [← probReal_compl_eq_one_sub (meas true)]
    exact wins G μ k _ _ fun x h ↦ (event false x _).mpr h
  have bi : μ.real (E false) ≤ G.success μ (V false) k false :=
    wins G μ k _ _ fun x h ↦ (flip false x _).mpr ((event true x _).mpr h)
  change |μ.real (E true) - μ.real (E false)| ≤ _
  have up := le_max_left (G.advantage μ (V true) k) (G.advantage μ (V false) k)
  have down := le_max_right (G.advantage μ (V true) k) (G.advantage μ (V false) k)
  unfold Game.advantage at up down ⊢
  exact abs_le.mpr ⟨by linarith only [br,bi,down],by linarith only [ar,ai,up]⟩

theorem over (x a b : ℝ) (h : x ≤ 2 * (max a b - 1/2)) :
    ENNReal.ofReal x ≤
      (ENNReal.ofReal (a-1/2) + ENNReal.ofReal (b-1/2)) +
      (ENNReal.ofReal (a-1/2) + ENNReal.ofReal (b-1/2)) := by
  apply (ENNReal.ofReal_le_ofReal h).trans
  rw [two_mul]
  have each : ENNReal.ofReal (max a b - 1/2) ≤
      ENNReal.ofReal (a-1/2) + ENNReal.ofReal (b-1/2) := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]
      exact le_add_self
    rw [max_eq_left h]
    exact le_self_add
  exact ENNReal.ofReal_add_le.trans (add_le_add each each)

theorem flipped (v : Bool) (t : Transcript U) :
    Game.Accept k false (answer v t) ↔ Game.Accept k true (answer (!v) t) := by
  cases v <;> cases h : t.guess <;> simp [Game.Accept,answer,h]

end Events

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem raw_votes (q : Nat → Nat) (z k : Nat) :
    let a := clipped q z k
    let p := rawExcess S hh (raw true q A a) q z k + rawExcess S hh (raw false q A a) q z k
    rawKI S hh A q z k ≤ p+p := by
  let D := (protocol S hh m q z).controller.source
  have meas := measurable D.game A z (fun a ↦ a.player (q z+1)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _)
  refine over _ _ _ (from_votes _ _ _ _ (fun b ↦ rawActor (raw b q A (clipped q z k)) q z)
    meas (fun b ↦ raw_accept S hh b A z k) ?_)
  intro v x w
  rw [raw_run S hh v A,raw_run S hh (!v) A]
  exact flipped _ _ _

theorem flex_votes (z k : Nat) :
    let a := clipped q z k
    let p := flexExcess S hh (flex true T a) z k + flexExcess S hh (flex false T a) z k
    flexKI S hh T z k ≤ p+p := by
  let D := ((protocol S hh m q z).derived (Derived.transform (S.enc z) (S.decode z))).tagged
    Derived.tags
  have meas := measurable D.game T z (fun a ↦ Tag.compile (Actor.select a)) k
    (fun _ _ ↦ D.measurable_accept _ _ _ _)
  refine over _ _ _ (from_votes _ _ _ _ (fun b ↦ flexActor (flex b T (clipped q z k)) z)
    meas (fun b ↦ flex_accept S hh b T z k) ?_)
  intro v x w
  rw [flex_run S hh v T,flex_run S hh (!v) T]
  exact flipped _ _ _

end Proofs.BeeKEM.Security.Live.Phase.Private.Binary
