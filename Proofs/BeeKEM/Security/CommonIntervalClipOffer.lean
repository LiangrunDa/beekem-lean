module

public import Proofs.BeeKEM.Security.CommonIntervalClipTrace
public import Proofs.BeeKEM.Security.LiveBroadcastCommonDynamic

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Growing.RepeatedRecovery
open Growing.RepeatedRecovery.Broadcast
open Growing.RepeatedRecovery.Broadcast.CommonRound (edge low high low_val high_val)

variable {P : Suite} {n m q h p more k limit : Nat} {a : User m}
    {t : Transcript (User m)} {A : Derived.Tagged P n m q}

def single (a : User m) (more q z : Nat) := CommonRound.menu a (z-1) more q

def endings (m q z : Nat) := ends m q (z+1)

theorem alignment (room : edge p more ≤ q+1) :
    restrict (others a) (p+1) ((single a more q (p+1)).mask 0) =
      (CommonRound.menu a p more q).mask 0 ∧
    restrict (others a) (p+1) ((endings m q (p+1)).mask (high q p more).succ) =
      (CommonRound.menu a p more q).mask 0 := by
  have fits : low q p ≤ high q p more := by
    have upper := high_val room
    rw [Fin.le_iff_val_le_val, low_val room]
    unfold edge Growing.RepeatedRecovery.target at upper
    omega
  have init : others a = (fun b ↦ decide (some b ≠ some a)) := by
    funext b; simp [others]
  change restrict (others a) (p+1) (Select.Interval.mask (some a) (low q p) (high q p more)) =
      Select.Interval.mask (some a) (low q p) (high q p more) ∧
    _ = Select.Interval.mask (some a) (low q p) (high q p more)
  rw [← piece_eq _ fits, low_val room, init, endings, ends_at, clip, max_eq_right (Nat.le_succ _)]
  exact ⟨rfl,rfl⟩

variable (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (k : Nat) (A : Derived.Tagged P n m q)

def Seen (a : User m) (more : Nat) (u : Transcript (User m)) : Prop :=
  ∃ p, Auto.summary (others a) (counter P n m) D f x k (A (Derived.tags x)) = (p+1,p+1) ∧
    edge p more ≤ q+1 ∧ CommonRound.Range a p more u

variable {D f x k A}

theorem Seen.offers (seen : Seen D f x k A a more t) (log : Timing.Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) :
    Auto.offers (single a more q) (all m) k (fun _ ↦ others a) (fun _ ↦ counter P n m)
      D f A x t ∧
    Auto.offers (fun z ↦ endings m q z) (all m) k (fun _ ↦ others a) (fun _ ↦ counter P n m)
      D f A x t := by
  obtain ⟨p, obs, room, run⟩ := seen
  have ok := run.valid room log safe
  simp only [Auto.offers, obs]
  exact ⟨⟨0, (alignment room).1.symm ▸ ok⟩,
    ⟨(high q p more).succ, (alignment room).2.symm ▸ ok⟩⟩

variable (D f x k A) (y : Nat → Bits n) (w : Nat → Bool)

local notation "u" => Public.visible (Game.run (Source.game (Data.derived D f)) (A (Derived.tags x)) k w (x,y))

theorem seen_dynamic {select : CommonRound.Dynamic.Early P m limit}
    (ok : CommonRound.Dynamic.Policy a more select (A (Derived.tags x)))
    (room : edge limit more ≤ q+1) : Seen D f x k A a more u := by
  obtain ⟨B, policy, eq⟩ := ok (D.initial x)
  have same : Auto.summary (others a) (counter P n m) D f x k (A (Derived.tags x)) =
      Auto.summary (others a) (counter P n m) D f x k B := by
    unfold Auto.summary Auto.position Auto.run
    rw [eq]
  have span := CommonRound.Dynamic.enough (i := select (D.initial x)) room
  have size : (select (D.initial x)).val + 1 ≤ q+1 := by
    unfold edge Growing.RepeatedRecovery.target at span
    omega
  obtain ⟨active, between, recover⟩ := ok.range D f x y w k
  exact ⟨_, same.trans (summary D f x k a B policy size), span, active, between, recover⟩

theorem seen_fixed (ok : CommonRound.Policy a p more (A (Derived.tags x)))
    (room : edge p more ≤ q+1) : Seen D f x k A a more u :=
  seen_dynamic D f x k A y w (CommonRound.Dynamic.fixed (p := Fin.last p) ok) room

theorem offers_fixed (ok : CommonRound.Policy a p more (A (Derived.tags x)))
    (room : edge p more ≤ q+1) (score : Game.Accept k true u) :
    Auto.offers (single a more q) (all m) k (fun _ ↦ others a) (fun _ ↦ counter P n m)
      D f A x u :=
  ((seen_fixed D f x k A y w ok room).offers
    (Timing.actual_derived D k (x,y) w (A (Derived.tags x)) f) score.1).1

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Sources P Unit)

theorem checked_endings
    (seen : ∀ᵐ ω ∂draws S m q h, ∀ bits,
      let tr := Public.visible ((D.derived f).game.run (A (Derived.tags ω)) k
        (fun _ ↦ false) (ω,bits))
      Game.Accept k true tr → ∃ count, Seen D f ω k A a count tr) :
    Auto.Checked (endings m q) (all m) k (fun _ ↦ others a) (fun _ ↦ counter P n m)
      D f A S := by
  refine seen.mono fun ω traces bits score ↦ ?_
  obtain ⟨_, run⟩ := traces bits score
  exact (run.offers (Timing.actual_derived D k (ω,bits) (fun _ ↦ false)
    (A (Derived.tags ω)) f) score.1).2

theorem checked_dynamic
    (ok : ∀ tag, ∃ select : CommonRound.Dynamic.Early P m limit,
      CommonRound.Dynamic.Policy a more select (A tag)) (room : edge limit more ≤ q+1) :
    Auto.Checked (single a more q) (all m) k (fun _ ↦ others a) (fun _ ↦ counter P n m)
      D f A S := by
  refine Filter.Eventually.of_forall fun ω bits score ↦ ?_
  obtain ⟨_, policy⟩ := ok (Derived.tags ω)
  exact ((seen_dynamic D f ω k A bits (fun _ ↦ false) policy room).offers
    (Timing.actual_derived D k (ω,bits) _ (A (Derived.tags ω)) f) score.1).1

theorem checked_fixed (ok : ∀ tag, CommonRound.Policy a p more (A tag))
    (room : edge p more ≤ q+1) :
    Auto.Checked (single a more q) (all m) k (fun _ ↦ others a) (fun _ ↦ counter P n m)
      D f A S :=
  checked_dynamic D f k A S (fun tag ↦ ⟨_, CommonRound.Dynamic.fixed (p := Fin.last p) (ok tag)⟩)
    room

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span
