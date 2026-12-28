module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignPositive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

open Lottery.Retry (mean)
variable {X : Type} {n : Nat}

theorem additive_mean (G : Fin n → (X → Prop) → ℝ) (add : ∀ j, Additive (G j)) :
    Additive (fun p ↦ mean fun j ↦ G j p) := by
  constructor
  · have h (j : Fin n) := (add j).1
    simp only [mean,h,Finset.sum_const_zero,zero_div]
  intro p s no
  have h (j : Fin n) := (add j).2 p s no
  simp only [mean,h,Finset.sum_add_distrib,add_div]

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable (hh : ∀ z, 0 < h z) (S : Setup P bits)

noncomputable def flexScore (T : Tagged P bits m q σ r) : Score m :=
  fun z k p ↦ mean fun j : Fin (Phase.Private.count r z) ↦
    Replay.localGap (q := q z) (hh z) (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z) p

theorem flex_actual (T : Tagged P bits m q σ r) (p : PublicEvent m) (z k : Nat) :
    flexScore hh S T z k (fun t ↦ Timing.Actual t.dag t.log ∧ p z k t) =
      flexGap hh S T p z k := by
  unfold flexScore flexGap
  refine congrArg mean (funext fun j ↦ congrArg diff ?_)
  exact Replay.Script.rate (high := Varying.positive q z) (S.K z) (S.e z) (Derived.transform (S.enc z) (S.decode z))
    (flexPlayer T j.val z) (S.S z) (Actor.tagged_limit (fix T j.val) z)
    (Family.space q z) (hh z) (fun _ run ↦ and_iff_right run.log.toActual)

noncomputable def rawScore (A : Phase.Private.Original P bits m σ r) (q : Nat → Nat) : Score m :=
  fun z k p ↦ mean fun j : Fin (Phase.Private.count r z) ↦
    Replay.localGap (q := q z) (hh z) (S.K z) (S.e z)
      Data.unchanged k (fun _ ↦ rawPlayer q A j.val z) (S.S z) p

theorem raw_actual (A : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (p : PublicEvent m) (z k : Nat) :
    rawScore hh S A q z k (fun t ↦ Timing.Actual t.dag t.log ∧ p z k t) =
      rawGap hh S A q p z k := by
  unfold rawScore rawGap
  refine congrArg mean (funext fun j ↦ congrArg diff ?_)
  exact Replay.Script.rate (high := Varying.positive q z) (S.K z) (S.e z) Data.unchanged
    (fun _ ↦ rawPlayer q A j.val z) (S.S z) (fun _ ↦ Actor.originals_limit q (fix A j.val) z)
    (Family.space q z) (hh z) (fun _ run ↦ and_iff_right run.log.toActual)

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_add (T : Tagged P bits m q σ r) (z k : Nat) :
    Additive (flexScore hh S T z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact additive_mean _ fun j : Fin (Phase.Private.count r z) ↦
    Replay.additive_gap (q := q z) (hh z) (S.K z) (S.e z)
      (Derived.transform (S.enc z) (S.decode z)) k (flexPlayer T j.val z) (S.S z)

theorem raw_add (A : Phase.Private.Original P bits m σ r) (q : Nat → Nat) (z k : Nat) :
    Additive (rawScore hh S A q z k) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  exact additive_mean _ fun j : Fin (Phase.Private.count r z) ↦
    Replay.additive_gap (q := q z) (hh z) (S.K z) (S.e z)
      Data.unchanged k (fun _ ↦ rawPlayer q A j.val z) (S.S z)

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
