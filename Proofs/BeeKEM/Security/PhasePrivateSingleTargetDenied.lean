module

public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetShadow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target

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

open Wide.Select.Common.Pack
open Agreement (Backend resulting)

variable {U Ω R : Type} {P : Suite} {n : Nat} [DecidableEq U]

def check (U R : Type) [DecidableEq U] : Route.Plan U R (ViewState U) Bool where
  boot _ := ⟨(none,∅),2⟩
  step s r _ := ⟨advance s r,20⟩
  key s r := ⟨allow s r,10⟩

theorem checked (b : Bool) (q : Nat) : ((check U R).policy b).Within q 24 where
  boot _ := by change 2 ≤ 24; decide
  step _ _ _ _ _ _ _ := by change 20 ≤ 24; decide
  allow _ _ _ _ r := by
    simp only [Route.Plan.policy,Route.Plan.admit,check]
    split
    · decide
    · change 13 ≤ 24; decide

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n))

theorem miss (s : Backend U Ω P) (src : D.Sourced s.1.1) (u : U) (c : Nat)
    (no : allow (forget (Live.project s.1)) (.challenge u c) = false) (b a : Bool) :
    (D.derived f).game.call k ω s (.challenge u c) (some b) =
      (D.derived f).game.call k ω s (.challenge u c) (some a) := by
  rw [exact_read D s src] at no
  have empty : D.controller.read s.1 u c = none := by
    cases e : D.controller.read s.1 u c with
    | none => rfl
    | some y => rw [e] at no; contradiction
  cases b <;> cases a <;> simp only [Source.game,Source.offer,Source.prepare,Offer.pick,
    Offer.fake,Data.derived,Controller.fetch,empty,Option.map_none]

theorem denied (s : Backend U Ω P) (src : D.Sourced s.1.1) (seed : s.1.1.seed = ω.1)
    (w v : Nat → Bool) (j : Nat) (a : Phase.Play U P n)
    (lock : (check U _).Kept false (forget (Live.project s.1)) a) :
    (D.derived f).game.execute k ω w j s a = (D.derived f).game.execute k ω v j s a := by
  induction a generalizing s j with
  | stop => rfl
  | ask r next ih =>
    rw [Route.Plan.Kept] at lock
    have eq : (D.derived f).game.call k ω s r (resulting r (w j)) =
        (D.derived f).game.call k ω s r (resulting r (v j)) := by
      rcases lock.1 with free | no
      · simp only [resulting,free,↓reduceIte]
      cases r with
      | challenge u c => exact miss D f k ω s src u c no _ _
      | _ => rfl
    let ans := (D.derived f).game.call k ω s r (resulting r (v j))
    have progress : D.Progress s.1.1 ans.state.1.1 := by
      unfold ans resulting
      rw [(D.derived_step f k ω s r (v j)).1]
      exact D.call_progress ..
    have keep := lock.2 ans.reply
    change (check U _).Kept false (advance (forget (Live.project s.1)) r) _ at keep
    rw [shadow D f k ω s src seed r (v j)] at keep
    unfold resulting at eq
    rw [Game.execute,Game.execute,eq]
    exact congrArg (fun a : Transcript U ↦ a.record r ans)
      (ih _ ans.state (progress.sourced src) (progress.seed.trans seed) _ keep)

theorem same (A : Phase.Player U P n) (lock : (check U _).Locked false A)
    (w v : Nat → Bool) :
    (D.derived f).game.run A k w ω = (D.derived f).game.run A k v ω :=
  denied D f k ω ((D.derived f).game.init k ω).1 (D.empty_sourced ω.1) rfl w v 0 _
    (lock ((D.derived f).game.init k ω).2)

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target
