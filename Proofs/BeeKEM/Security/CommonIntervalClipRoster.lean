module

public import Proofs.BeeKEM.Security.CommonIntervalClipRanks
public import Proofs.BeeKEM.Security.CommonIntervalClipClass

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Growing.RepeatedRecovery.Broadcast
open Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

variable {P : Suite} {m n q h k L : Nat} {a : User m} {B : Player P n m}

def half (q : Nat) := max 1 ((q-2)/2)

def size (m q : Nat) := max 1 (min m (Nat.sqrt q))

theorem half_pos (q : Nat) : 0 < half q := Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem size_pos (m q : Nat) : 0 < size m q := Nat.zero_lt_one.trans_le (le_max_left _ _)

theorem size_le (m q : Nat) : size m q ≤ q+1 :=
  max_le (Nat.succ_le_succ (Nat.zero_le _))
    ((min_le_right _ _).trans ((Nat.sqrt_le_self _).trans (Nat.le_succ _)))

theorem size_poly {m q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ size (m z) (q z)) := by
  obtain ⟨c,b,le⟩ := pq.add (PolyBound.const 1)
  exact ⟨c,b,fun z hz ↦ (size_le _ _).trans (le z hz)⟩

theorem small (s : Stage m) (fit : s.budget ≤ q) :
    s.members.others.length < size m q := by
  have few : s.members.others.length < m := by have := s.members.size; omega
  have affordable : s.members.others.length < Nat.sqrt q := by
    apply Nat.le_sqrt.mpr
    refine (Nat.mul_le_mul_right _ (Nat.le_succ (s.members.others.length+1))).trans ?_
    change (s.members.others.length + 2) * (s.members.others.length + 1) ≤ q
    unfold Stage.budget Growing.RepeatedRecovery.Broadcast.capacity at fit
    omega
  exact (lt_min few affordable).trans_le (le_max_right _ _)

structure Bounded (a : User m) (q L : Nat) (B : Player P n m) : Prop where
  limit : Game.QueryBound B (q+1)
  run : ∀ {h : Nat} (D : Data (User m) (Draw P m q h) P n)
    (f : Transform (Draw P m q h) n) (x : Draw P m q h) (k : Nat)
    (y : Nat → Bits n) (w : Nat → Bool),
    ∃ r < L, Span.Seen D f x k (fun _ ↦ B) a r
      (Public.visible ((D.derived f).game.run B k w (x,y)))

theorem Bounded.of_counted (ok : Span.Counted a q B) : Bounded a q (half q) B := by
  refine ⟨ok.limit,?_⟩
  intro h D f x k y w
  obtain ⟨r, p, obs, room, run⟩ := ok.visible D f x k y w
  refine ⟨r, ?_, p, obs, room, run⟩
  unfold CommonRound.edge Growing.RepeatedRecovery.target at room
  unfold half
  omega

theorem Bounded.warm {A : Player P (n+1) m} (ok : Span.AdaptiveStops a q A) :
    Bounded a q (size m q) A := by
  refine ⟨ok.limit,?_⟩
  intro h D f x k y w
  obtain ⟨plan, vote, fits, rfl⟩ := ok
  let z := Warm.selected (D.publicInputs x) k plan
  have enough : z.stage.budget ≤ q := Warm.covered _ _ _ fits
  have run := (z.stage.policy P n vote enough).range D f x y w k
  refine ⟨z.last.others.length,small z.stage enough,z.early,?_,z.stage.room enough,?_⟩
  · exact Span.observed_warm D f x _ _ k vote plan fits
  rw [Warm.same_run k vote D f x y w plan fits]
  exact ⟨run.active,run.between,run.recover⟩

theorem Bounded.to_counted (ok : Bounded a q L B) : Span.Counted a q B := by
  refine ⟨ok.limit,?_⟩
  intro h D f x k y w
  obtain ⟨r, _, seen⟩ := ok.run D f x k y w
  exact ⟨r,seen⟩

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (S : Sources P Unit) (founder : Tags P q → User m) {A : Derived.Tagged P n m q}
    (bound : ∀ tag, Bounded (founder tag) q L (A tag))

include bound

theorem rank_checked (pos : 0 < L) :
    Checked (menus (thresholds q L pos) (rank L) m) (all m) k
      (fun t ↦ Span.others (founder t)) (fun _ ↦ Span.counter P n m) D f A S := by
  refine Filter.Eventually.of_forall fun x y score ↦ ?_
  obtain ⟨_, lt, run⟩ := (bound (Derived.tags x)).run D f x k y (fun _ ↦ false)
  exact rank_offers run lt (Timing.actual_derived D k (x,y) (fun _ ↦ false)
    (A (Derived.tags x)) f) score.1

theorem rank_scored :
    Scored (abundant (pool (rank (q := q) L) m) (2^(L+1)) k (all m)) k
      (fun t ↦ Span.others (founder t)) (fun _ ↦ Span.counter P n m) D f A S := by
  refine Filter.Eventually.of_forall fun x y score ↦ ?_
  obtain ⟨_, lt, run⟩ := (bound (Derived.tags x)).run D f x k y (fun _ ↦ false)
  exact rank_dense run lt (Timing.actual_derived D k (x,y) (fun _ ↦ false)
    (A (Derived.tags x)) f) score.1

theorem all_checked {M : Nat} {R : Rows q M} (good : Enough (2^(L+1)) R) :
    Checked (menus R (rank L) m) (all m) k
      (fun t ↦ Span.others (founder t)) (fun _ ↦ Span.counter P n m) D f A S :=
  good.checked (rank_scored D f S founder bound)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared
