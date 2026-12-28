module

public import Proofs.BeeKEM.Security.VisibleRouteFiltered
public import Proofs.BeeKEM.Security.VisibleRouteStages
public import Proofs.BeeKEM.Security.VisibleRoutePivot
public import Proofs.BeeKEM.Security.VisibleRouteChain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)
open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Private.Window
open Attention (mass)
open Transfer.Supported.UniformTests.Certificates.Local
open Transfer.Supported.Typical.Balance

namespace Wallet

open FrontierBound
open Pinned (Schedule)
open Agreement

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {d : Nat}
    {u : Many.Test m q}

open VisibleRoute.Prefix (chain combine)

def Adjacent (m q : Nat → Nat) (w : Schedule q) (F : Nat → Nat → Nat → ℝ) : Prop :=
  ∀ (j : ∀ z, Slot (q z)) (b : ∀ z, User (m z)),
    Negligible fun z ↦
      let a := VisibleRoute.Prefix.index (j z).val (b z)
      ENNReal.ofReal |F z (w.win z) (a+1) - F z (w.win z) a|

theorem Adjacent.ends {w : Schedule q} {F : Nat → Nat → Nat → ℝ}
    (steps : Adjacent m q w F) (pm : PolyBound m) (pq : PolyBound q) :
    Negligible fun z ↦ ENNReal.ofReal
      |F z (w.win z) (VisibleRoute.Prefix.length m q z) - F z (w.win z) 0| := by
  refine chain (f := fun z ↦ F z (w.win z)) (VisibleRoute.Prefix.poly pm pq)
    (VisibleRoute.Prefix.pos m q) ?_
  intro a
  choose j b eq using fun z ↦ VisibleRoute.Prefix.index_exists (q := q z) (m := m z) (a z)
  simpa only [eq] using steps j b

theorem Adjacent.of_all {w : Schedule q} {F : Nat → Nat → Nat → ℝ}
    (low : ∀ a : Nat → Nat, Negligible fun z ↦ ENNReal.ofReal |F z (w.win z) (a z)|) :
    Adjacent m q w F := by
  intro j b
  let t := fun z ↦ VisibleRoute.Prefix.index (j z).val (b z)
  apply ((low (fun z ↦ t z+1)).add (low t)).mono
  intro z
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub _ _)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}
    (pm : PolyBound m) (pq : PolyBound q)

def FlexSteps (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Many.Test m q) :=
  ∀ (C : FlexCase P bits m q) (w : Schedule q),
    Many.Isolated.FlexYes hh S w u C.player → Adjacent m q w (VisibleRoute.Prefix.flexGap hh S C)

include pq in
theorem flex_needed (all : Target.FlexTest hh S m q) : FlexSteps hh S u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w _
  apply Adjacent.of_all
  intro a
  have low := (all C.d (VisibleRoute.Prefix.flex a C.player)
    (VisibleRoute.Prefix.flex_fast a pq C.fast)
    (VisibleRoute.Prefix.flex_before a C.before)).schedule w.win w.pos
  simpa only [Phase.Private.flex_eq,magnitude,VisibleRoute.Prefix.flex_total] using low

include pm pq in
theorem flex_of_steps
    (base : ∀ C : FlexCase P bits m q, UniformSmall (flexKI S hh (VisibleRoute.flex C.player)))
    (steps : FlexSteps hh S u) : Transfer.FlexTarget hh S u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w yes
  have low := (base C).schedule w.win w.pos
  have near := (steps C w yes).ends pm pq
  simp only [VisibleRoute.Prefix.flex_end,VisibleRoute.Prefix.flex_begin] at near
  rw [Phase.Private.flex_eq] at low
  apply (combine near low).mono
  intro z
  rw [magnitude,yes.rate]

def RawSteps (hh : ∀ z, 0 < h z) (S : Setup P bits) (u : Many.Test m q) :=
  ∀ (C : RawCase P bits m q) (w : Schedule q),
    Many.Isolated.RawYes hh S w u C.player → Adjacent m q w (VisibleRoute.Prefix.rawGap hh S C)

include pq in
theorem raw_needed (all : Target.RawTest hh S m q) : RawSteps hh S u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w _
  apply Adjacent.of_all
  intro a
  have low := (all C.d (VisibleRoute.Prefix.raw a C.player)
    (VisibleRoute.Prefix.raw_fast a pq C.fast)
    (VisibleRoute.Prefix.raw_before a C.before)).schedule w.win w.pos
  simpa only [Phase.Private.raw_eq,magnitude,VisibleRoute.Prefix.raw_total] using low

include pm pq in
theorem raw_of_steps
    (base : ∀ C : RawCase P bits m q, UniformSmall (rawKI S hh (VisibleRoute.raw C.player) q))
    (steps : RawSteps hh S u) : Transfer.RawTarget hh S u := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  intro C w yes
  have low := (base C).schedule w.win w.pos
  have near := (steps C w yes).ends pm pq
  simp only [VisibleRoute.Prefix.raw_end,VisibleRoute.Prefix.raw_begin] at near
  rw [Phase.Private.raw_eq] at low
  apply (combine near low).mono
  intro z
  rw [magnitude,yes.rate]

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
