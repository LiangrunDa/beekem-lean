module

public import Proofs.BeeKEM.Security.PhasePrivateScore
public import Proofs.BeeKEM.Security.PhaseCostPruneReliability

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount)

open Randomize (product)
open Common
open Oracle
open Phase.Meter (rawCollect flexCollect rawCollect_steps flexCollect_steps)

open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.FixedCoins (Algorithm Algorithms)
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter.Actor (originals tagged)
open Randomize.Meter (Mode)
open Joint.Meter (simulate)
open Learning.Meter (every_valid)

variable {P : Nat → Suite} {bits m q h N r : Nat → Nat} {σ : Nat → Type}
    {J : Cuts q N} {ι : Type*}

open Residual (magnitude)
open Prune.Sampling

variable (S : Setup P bits) (hh : ∀ z, 0 < h z)
    (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

abbrev Sample (P : Nat → Suite) (bits m q h r : Nat → Nat) (z : Nat) :=
  Bits (r z) × Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))

def rawBad (q : Nat → Nat) (z k : Nat) (w : Nat → Bool) : Set (Sample P bits m q h r z) :=
  {ω | ¬ ((protocol S hh m q z).controller.final
    ((read A z ω.1).value.player (q z+1)) k w ω.2).Correct}

def flexBad (z k : Nat) (w : Nat → Bool) : Set (Sample P bits m q h r z) :=
  {ω | ¬ ((protocol S hh m q z).derivedFinal (Derived.transform (S.enc z) (S.decode z))
    (Actor.select (read T z ω.1).value (Derived.tags ω.2.1)) k w ω.2).Correct}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

def RawReliable (q : Nat → Nat) : Prop := ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → ∀ w,
  distribution S m q h r z {x | x ∈ rawBad S hh A q z k w ∨
    ((rawGame S hh m q r z).run (rawActor A q z) k w x).autoWin = true} ≤ ε z

def FlexReliable : Prop := ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → ∀ w,
  distribution S m q h r z {x | x ∈ flexBad S hh T z k w ∨
    ((flexGame S hh m q r z).run (flexActor T z) k w x).autoWin = true} ≤ ε z

theorem bound (z : Nat) {E : Set (Sample P bits m q h r z)}
    (sub : ∀ x ∈ E, ¬ S.Works m q h hh z x.2.1) :
    distribution S m q h r z E ≤
      draws (S.S z) (m z) (q z) (h z) {x | ¬ S.Works m q h hh z x} := by
  let μ := law (draws (S.S z) (m z) (q z) (h z)) (uniform (bits z))
  let B : Set (Coins (Draw (P z) (m z) (q z) (h z)) (Bits (bits z))) :=
    {x | ¬ S.Works m q h hh z x.1}
  have snd : MeasurePreserving Prod.snd (distribution S m q h r z) μ := measurePreserving_snd
  refine (measure_mono (t := Prod.snd ⁻¹' B) (fun {x} e ↦ sub x e)).trans ?_
  refine (Measure.le_map_apply snd.measurable.aemeasurable _).trans ?_
  rw [snd.map_eq]
  exact S.bound_law hh z (fun _ e ↦ e)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).Coins]

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
include pm pq ph room small

theorem raw_reliable : RawReliable S hh A q := by
  refine ⟨_,S.simultaneous hh pm pq ph room small,fun z k _ w ↦ ?_⟩
  apply bound
  intro x bad all
  let act := (read A z x.1).value
  have good := (all x.2.2 k w (act.player (q z+1)) (act.queryBound _)).1
  simp only [rawGame,rawActor,run] at bad
  exact bad.elim (fun no ↦ no good.1) (fun e ↦ Bool.false_ne_true (good.2.symm.trans e))

theorem flex_reliable : FlexReliable S hh T := by
  refine ⟨_,S.simultaneous hh pm pq ph room small,fun z k _ w ↦ ?_⟩
  apply bound
  intro x bad all
  let act := (read T z x.1).value
  let tag := Derived.tags x.2.1
  have good := (all x.2.2 k w (Actor.select act tag) (Actor.select_queries act tag)).2
    (Derived.transform (S.enc z) (S.decode z))
  simp only [flexGame,flexActor,run,Source.compiled_run] at bad
  exact bad.elim (fun no ↦ no good.1) (fun e ↦ Bool.false_ne_true (good.2.symm.trans e))

end Proofs.BeeKEM.Security.Live.Phase.Private
