module

public import Proofs.BeeKEM.Security.LiveBroadcastRevealStep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Warm (Outcome End)
open Common.Route.Adaptive.Prefix (actual required)
open Common.Route.Adaptive.Prefix.Auto (follow)

variable {m n q h k j d : Nat} {a : User m}

variable (D : Data (User m) (Draw P m q h) P (n+1)) (f : Transform (Draw P m q h) (n+1))
    (x : Draw P m q h) (t : Nat → Bits (n+1)) (w : Nat → Bool) (k : Nat)

local notation "I" => D.publicInputs x
local notation "act" => Common.Route.Adaptive.Prefix.actual D f x t w k
local notation "go" => follow D f x t w k
local notation "σ" => Warm.state I
local notation "keys" => D.initial x
local notation "readAt" => signal D f x k

abbrev Tail (P : Suite) (m n : Nat) := Wave.Tail (User m) P (n+1)

def legacy (a : User m) (next : Tail P m n) : Tail P m n := fun hs ↦
  .ask (.update a) fun y ↦ .ask (.compromise a) fun z ↦ next (hs ++ [y,z])

theorem triple (a : User m) (d : Nat) (hs : Replies P m n)
    (next : Signal P n → Tail P m n) (old : Tail P m n)
    (same : ∀ ys, Extends (go 0 (stage I a (d+1)) (next (readAt a d) ys)).2
      (go 0 (σ a (d+1)) (old ys)).2) :
    Extends (go 0 (stage I a d) (Plan.ask (a := a) d next hs)).2
      (go 0 (σ a d) (legacy a old hs)).2 := by
  have legacy_step : (act 0 (σ a d) (.update a)).1 = σ a (d+1) := Warm.step I k a d
  have legacy_leak : (act 0 (σ a (d+1)) (.compromise a)).1 = σ a (d+1) := rfl
  have actual_leak := snap D f x t w k a d 0
  simp only [Plan.ask, legacy, follow, Request.cost, Nat.add_zero, move, legacy_step, legacy_leak,
    actual_leak.1, actual_leak.2, answer, inspect]
  refine Extends.pair ?_ _ _ _ rfl
  refine Extends.pair ?_ _ _ _ rfl
  apply Extends.reveal
  exact same _

theorem unroll (z : Outcome a) (d : Nat) (lt : d < z.early) (vote : Bool → Bool) :
    z.tail (P := P) (n := n) vote d = legacy a (z.tail vote (d+1)) := by
  unfold Warm.Outcome.tail
  rw [z.next lt]
  unfold legacy
  simp only [perform, List.append_assoc, List.cons_append, List.nil_append]

theorem last (z : Outcome a) (vote : Bool → Bool) (hs : Replies P m n) :
    Extends (go 0 (stage I a (z.early+1)) (z.tail vote z.early hs)).2
      (go 0 (σ a (z.early+1)) (z.tail vote z.early hs)).2 := by
  have eq : stage I a (z.early+1) = reserve (ledger a (z.early+1)) (σ a (z.early+1)) := by
    simp [stage, reserve, Warm.state]
  rw [eq, same D f x t w k _ _ _ _ (tail z vote hs)]
  exact Extends.refl _

variable (B : Plan P n a)

theorem correspond (r d : Nat) (ls : Inbox P n) (hs : Replies P m n) :
    let z := B.resolve keys (readAt a) r d ls
    Extends (go 0 (stage I a (d+1)) (B.after keys r d ls hs)).2
      (go 0 (σ a (d+1)) (z.tail B.vote d hs)).2 := by
  induction r generalizing d ls hs with
  | zero => exact last D f x t w k (B.endAt keys d ls) _ _
  | succ r ih =>
    rw [Plan.resolve, Plan.after]
    split
    · let z := B.resolve keys (readAt a) r (d+1) (readAt a (d+1)::ls)
      have lt : d < z.early := B.advances _ _ _ _ _
      dsimp only
      rw [unroll _ d lt]
      exact triple D f x t w k a (d+1) hs _ _ (fun ys ↦ ih _ _ ys)
    · exact last D f x t w k (B.endAt keys d ls) _ _

open Common.Route.Adaptive.Prefix

def chosen := B.result keys (readAt a)

theorem end_cost (ok : B.Fits q) :
    (chosen D f x k B).stage.budget ≤ q :=
  (Nat.le_add_right _ _).trans (B.result_fits keys (readAt a) ok)

theorem aligned (ok : B.Fits q) :
    let z := chosen D f x k B
    Extends (Public.visible ((D.derived f).game.run B.player k w (x,t)))
      (Public.visible ((D.derived f).game.run ((z.stage.run P n B.vote).player (q+1)) k w (x,t))) := by
  let z := chosen D f x k B
  have fit := end_cost D f x k B ok
  dsimp only
  rw [← Auto.run_eq, ← Auto.run_eq, z.compiled P n B.vote fit, Auto.run, Auto.run]
  rw [z.initial]
  simp only [Plan.player, perform]
  rw [follow,follow]
  refine Extends.pair ?_ _ _ _ rfl
  exact triple D f x t w k a 0 [_ ,_] _ (z.tail B.vote 0)
    (fun hs ↦ correspond D f x t w k B _ _ _ hs)

theorem range (ok : B.Fits q) :
    let z := chosen D f x k B
    Range a z.early z.last.others.length ((D.derived f).game.run B.player k w (x,t)) := by
  let z := chosen D f x k B
  have fixed := (z.stage.policy P n B.vote (end_cost D f x k B ok)).range D f x t w k
  have span := (aligned D f x t w k B ok).range ⟨fixed.active,fixed.between,fixed.recover⟩
  exact ⟨span.active,span.between,span.recover⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.OpeningReads
