module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsIff

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Prefixes

open Attention (noEdit)
open SplitRows (rowFee separation)
open LeafChoice (blocked)
open Names (untouched)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

def SmallVolume (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ J : Limits, onEligible d p fun z k t ↦
    separation (Varying.positive q z) k (d z).2.2.1 t ≤ J.orders.amount z ∧
    TracePlan.volume (Varying.positive q z) (d z).2.2.1 t ≤ J.rows.amount z

theorem Frequent.volume (ok : Frequent d p) : SmallVolume d p := by
  obtain ⟨J,all⟩ := ok
  refine ⟨J,fun z k hk le t need ↦ ?_⟩
  have good := Retention.mandatory (Varying.positive q z)
    ((need.2.1.checked need.2.2.1).mpr need.2.2.2.2)
  have yes := all z k hk le t need
  exact ⟨SplitRows.separation_le good yes,SplitRows.volume_le (Varying.positive q z) yes⟩

theorem volume_iff {R : Nat → Nat} (lg : Cover.Logarithmic R)
    (few : onEligible d p fun z _ t ↦ (Activity.earlier (d z).2.2.1 t).card ≤ R z) :
    SmallVolume d p ↔ Frequent d p := by
  refine ⟨?_,Frequent.volume⟩
  rintro ⟨J,all⟩
  have e : PolyBound (fun z ↦ 4^(R z)) := by
    have high := (Cover.log_iff.mp lg).mul (Cover.log_iff.mp lg)
    simpa only [← mul_pow,show (2:Nat)*2 = 4 from rfl] using high
  let B := multiply J.rows e (fun _ ↦ by positivity)
  refine ⟨⟨J.orders,B⟩,fun z k hk le t need ↦ ?_⟩
  have good := Retention.mandatory (Varying.positive q z)
    ((need.2.1.checked need.2.2.1).mpr need.2.2.2.2)
  obtain ⟨sep,vol⟩ := all z k hk le t need
  have low : rowFee (Varying.positive q z) k (d z).2.2.1 t ≤ B.amount z := by
    refine (SplitRows.row_volume _ _ _ _).trans ?_
    rw [mul_comm]
    exact Nat.mul_le_mul vol ((Nat.pow_le_pow_left (by decide : 3 ≤ 4) _).trans
      (Nat.pow_le_pow_right (by decide) (few z k hk le t need)))
  exact (SplitRows.enough_iff good low).mpr sep

def counts (d : Target.Selectors m q) (r a : Nat) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    Shapes.needs d z k t → TracePlan.Regular i t ∧ Disjoint (untouched i t) (blocked k t) ∧
      min (untouched i t).card (blocked k t).card ≤ r ∧
      (Activity.earlier i t).card ≤ Nat.log (3*height q z) (z^a+1)

def price (pm : PolyBound m) (r a : Nat) : Limits :=
  ⟨⟨_,Phase.Learning.BatchFit.Many.Meter.pow_poly (pm.add (PolyBound.const 1)) r,
    fun z ↦ pow_pos (Nat.succ_pos (m z)) r⟩,Exclusion.scale a⟩

theorem counts_sub (pm : PolyBound m) (d : Target.Selectors m q) (r a : Nat) :
    RealSub q (exceptFor (safe d (price pm r a))) (exceptFor (counts d r a)) := by
  intro z k _ _ t run bad yes
  apply bad
  intro need
  obtain ⟨reg,free,small,few⟩ := yes need
  have heightPos := Varying.positive q z
  have cost : rowFee heightPos k (d z).2.2.1 t ≤ z^a+1 :=
    (SplitRows.row_height heightPos _ _ _).trans
      ((Nat.pow_le_pow_right (by positivity) few).trans (Nat.pow_log_le_self _ (Nat.succ_ne_zero _)))
  exact (SplitRows.regular_fits run need.1 reg free ((SplitRows.separate_pow free).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) small)) cost).2

end Prefixes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
