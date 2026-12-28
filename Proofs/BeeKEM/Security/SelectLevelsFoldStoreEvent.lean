module

public import Proofs.BeeKEM.Security.SelectLevelsFoldStoreRate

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

def Guarded (d : Target.Selectors m q) (p : Flags m) (u : Spot.Test m q) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → Screens (p z) k (d z).2.2.1 (u.run z k)

def tests (w : Schedule q) (u : Spot.Test m q) : Immediate.Tests m :=
  fun z ↦ u.run z (w.win z)

theorem paid (w : Schedule q) (u : Spot.Test m q) : Immediate.Paid q (tests w u) := by
  obtain ⟨v,pv,low⟩ := u.cheap
  exact ⟨v,pv,fun z ↦ low z (w.win z) (w.pos z)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : Flags m} {u : Spot.Test m q}
    {d : Target.Selectors m q} (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)

include room

theorem flex_selected (w : Schedule q) (T : FlexCase P bits m q)
    (good : Guarded T.d p u) (z : Nat) :
    totalFlex (Varying.positive (expanded m q)) S
      (Immediate.tagged S.fill w p (tests w u) T.player) z 1 =
      flexEvent hh S T (event u) z (w.win z) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  rw [← FinalTests.flex_total hh S T u w.win z,totalFlex,one_tape,Residual.flexTotal,
    Immediate.flex_player,totalFlex,one_tape,Residual.flexTotal,FinalTests.flex_player]
  let B := fun ids ↦ EndFilter.wrap (u.run z (w.win z)) (flexPlayer T.player 0 z ids)
  have lim : ∀ ids, Game.QueryBound (B ids) (q z+1) :=
    fun ids y ↦ Reserve.limited (Actor.tagged_limit (fix T.player 0) z ids y) _ _
  have eq := Height.flex_rate (hh z) (S.K z) (S.e z) (S.S z) (S.independent z)
    (w.win z) B lim (room z) (Varying.positive (expanded m q) z) (upper m q z) (S.enc z) (S.decode z)
  have big := Padding.flex_rate (longer m q z) (Varying.positive (expanded m q) z)
    (S.K z) (S.e z) (S.S z) (w.win z) B lim (upper m q z) (S.enc z) (S.decode z)
  apply congrArg diff
  refine Eq.trans ?_ (eq.trans big).symm
  exact Storage.flex_rate (a := T.d z) _ _ _ _ _ _ _
    (fun ids ↦ flexPlayer T.player 0 z (ids ∘ Collect.slot (longer m q z)))
    (good _ _ (w.pos z) (w.cap z)) (w.pos z) (fun _ ↦ T.before z 0 _)

theorem raw_selected (w : Schedule q) (A : RawCase P bits m q)
    (good : Guarded A.d p u) (z : Nat) :
    totalRaw m (expanded m q) (height (expanded m q)) (Varying.positive (expanded m q)) S
      (Immediate.original S.fill w p (tests w u) A.player) z 1 =
      rawEvent hh S A (event u) z (w.win z) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  rw [← FinalTests.raw_total hh S A u w.win z,totalRaw,one_tape,Residual.rawTotal,
    Immediate.raw_player,totalRaw,one_tape,Residual.rawTotal,FinalTests.raw_player]
  let B := EndFilter.wrap (u.run z (w.win z)) (rawPlayer q A.player 0 z)
  have lim : Game.QueryBound B (q z+1) :=
    fun y ↦ Reserve.limited (Actor.originals_limit q (fix A.player 0) z y) _ _
  have eq := Height.raw_rate (hh z) (S.K z) (S.e z) (S.S z) (S.independent z)
    (w.win z) (room z) (Varying.positive (expanded m q) z) (upper m q z) B lim
  have big := Padding.raw_rate (longer m q z) (Varying.positive (expanded m q) z)
    (S.K z) (S.e z) (S.S z) (w.win z) (upper m q z) B lim
  apply congrArg diff
  refine Eq.trans ?_ (eq.trans big).symm
  exact Storage.raw_rate (a := A.d z) _ _ _ _ _ _
    (good _ _ (w.pos z) (w.cap z)) (w.pos z) (A.before z 0)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
