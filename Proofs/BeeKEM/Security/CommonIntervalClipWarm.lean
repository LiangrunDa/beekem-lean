module

public import Proofs.BeeKEM.Security.CommonIntervalClipOffer
public import Proofs.BeeKEM.Security.LiveBroadcastWarmScript

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span

open IdealSecret SingleChallenge Batch.Path
open Growing.RepeatedRecovery
open Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

variable {P : Suite} {n m q h : Nat} {a : User m}

theorem invites (z : Warm.Outcome a) :
    ∃ rs, z.rest z.early = .add a z.last.second :: rs := by
  obtain ⟨rs, eq⟩ := starts a z.last.second z.early Warm.watch z.last.others
  rw [Warm.observe_all] at eq
  have split := z.split (le_refl _)
  unfold Warm.Outcome.first Broadcast.Adaptive.initial at split
  dsimp only at split
  rw [eq, List.append_assoc, List.cons_append] at split
  exact ⟨_, List.append_cancel_left split.symm⟩

variable (D : Data (User m) (Draw P m q h) P (n+1))
    (f : Transform (Draw P m q h) (n+1)) (x : Draw P m q h)
    (t : Nat → Bits (n+1)) (w : Nat → Bool) (k : Nat)

local notation "I" => D.publicInputs x
local notation "Hs" => List (Response P (n+1) m)
local notation "Next" => Continuation P (n+1) m
local notation "Ans" => Response P (n+1) m

def watchFrom (a : User m) (d : Nat) (L : Next) : Nat × Nat :=
  let y := Auto.scan (others a) (counter P (n+1) m) d
    (Auto.follow D f x t w k 0 (Warm.state I a d) L).1
  (y.1, max d y.2)

local notation "watching" => watchFrom D f x t w k a

theorem watch_add (d : Nat) (b : User m) (go : Ans → Next) :
    watching d (.ask (.add a b) go) = (d,d) := by
  change (d, max d 0) = _
  rw [Nat.max_zero]

theorem watch_pair (d : Nat) (go : Ans → Ans → Next) (room : d+1 ≤ q+1) :
    ∃ y z, Warm.inspect z = Warm.held I k a (d+1) ∧
      watching d (.ask (.update a) fun y ↦ .ask (.compromise a) (go y)) =
        watching (d+1) (go y z) := by
  have post : (actual D f x t w k 0 (Warm.state I a d) (.update a)).1 =
      Warm.state I a (d+1) := Warm.step I k a d
  have fresh : required q (Warm.state I a d) (.update a) = d+1 := by
    simp only [Warm.state, required, Option.elim_some,
      Option.isSome_iff_exists.mpr (solo_leader I a d).member, ↓reduceIte,
      solo_rank, Repeated.slot_val room, Nat.add_sub_cancel]
  have leak : required q (Warm.state I a (d+1)) (.compromise a) = d+1 := by
    simp only [Warm.state, required, Option.elim_some, solo_rank, Nat.add_sub_cancel,
      min_eq_right room]
  unfold watchFrom
  simp only [Auto.follow, Auto.scan, Auto.barrier, counter, others, ne_eq, not_true_eq_false,
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, post, fresh, leak,
    ← max_assoc, max_eq_right (Nat.le_succ _), max_self]
  exact ⟨_, _, rfl, rfl⟩

variable (vote : Bool → Bool)

theorem watch_rule (r : Warm.Rule P a) (d : Nat) (hs : Hs) (ok : r.Fits q d) :
    let z := r.resolve (Warm.held I k a) d
    watching (d+1) (r.run vote d hs) = (z.early+1,z.early+1) := by
  induction r generalizing d hs with
  | finish last =>
    let z : Warm.Outcome a := ⟨d,last⟩
    obtain ⟨rs, invite⟩ := invites z
    change watching (d+1) (Live.Wave.perform _ (z.rest z.early) hs) = _
    rw [invite, Live.Wave.perform]
    exact watch_add D f x t w k _ _ _
  | again next ih =>
    have budget := (next []).budget (ok [])
    rw [Warm.Rule.run, Warm.Rule.resolve]
    obtain ⟨_, _, same, eq⟩ := watch_pair (a := a) D f x t w k (d+1)
      (fun y z ↦ (next (Warm.inspect z)).run vote (d+1) (hs ++ [y,z])) (by omega)
    rw [eq, same]
    exact ih _ _ _ (ok _)

theorem observed_warm (plan : Warm.Policy P a) (fits : Warm.Fits q plan) :
    let z := Warm.selected I k plan
    Auto.position (others a) (counter P (n+1) m) D f x t w k (Warm.player n plan vote) =
      (z.early+1,z.early+1) := by
  let hello : Ans := .inl (.ready (D.initial x))
  let c := (actual D f x t w k 0 (none,∅) (.create a [])).2
  let go := fun (y z : Ans) ↦ (plan (D.initial x) (Warm.inspect z)).run vote 0 [hello,c,y,z]
  obtain ⟨_, _, same, eq⟩ := watch_pair (a := a) D f x t w k 0 go (Nat.succ_le_succ (Nat.zero_le _))
  have begin :
      Auto.position (others a) (counter P (n+1) m) D f x t w k (Warm.player n plan vote) =
        watching 0 (.ask (.update a) fun y ↦ .ask (.compromise a) (go y)) := by
    unfold Auto.position Auto.run watchFrom
    simp only [Warm.player, Auto.follow, Auto.scan, counter, Auto.barrier, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, required, Nat.zero_max]
    rfl
  rw [begin, eq]
  unfold go
  rw [same]
  exact watch_rule D f x t w k vote _ 0 _ (fits _ _)

def AdaptiveStops (a : User m) (q : Nat) (A : Player P (n+1) m) : Prop :=
  ∃ plan : Warm.Policy P a, ∃ vote, Warm.Fits q plan ∧ A = Warm.player n plan vote

variable {A : Derived.Tagged P (n+1) m q}

theorem AdaptiveStops.limit {B : Player P (n+1) m} (ok : AdaptiveStops a q B) :
    Game.QueryBound B (q+1) := by
  obtain ⟨plan, test, fit, rfl⟩ := ok
  exact Warm.bound test plan fit n

theorem AdaptiveStops.seen (ok : AdaptiveStops a q (A (Derived.tags x))) :
    ∃ more, Seen D f x k A a more
      (Public.visible ((D.derived f).game.run (A (Derived.tags x)) k w (x,t))) := by
  obtain ⟨plan, test, fit, eq⟩ := ok
  let z := Warm.selected I k plan
  have enough : z.stage.budget ≤ q := Warm.covered _ _ _ fit
  have valid := (z.stage.policy P n test enough).range D f x t w k
  refine ⟨z.last.others.length, z.early, ?_, z.stage.room enough, ?_⟩
  · rw [eq]
    exact observed_warm D f x _ _ k test plan fit
  rw [eq, Warm.same_run k test D f x t w plan fit]
  exact ⟨valid.active, valid.between, valid.recover⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

theorem warm_checked (founder : Tags P q → User m)
    (ok : ∀ tag, AdaptiveStops (founder tag) q (A tag)) :
    Auto.Checked (endings m q) (all m) k (fun tag ↦ others (founder tag))
      (fun _ ↦ counter P (n+1) m) D f A S := by
  refine Filter.Eventually.of_forall fun ω bits score ↦ ?_
  obtain ⟨_, run⟩ := (ok (Derived.tags ω)).seen (A := A) D f ω bits (fun _ ↦ false) k
  exact (run.offers (Timing.actual_derived D k (ω,bits) (fun _ ↦ false)
    (A (Derived.tags ω)) f) score.1).2

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span
