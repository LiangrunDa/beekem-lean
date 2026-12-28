module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsBook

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

structure Limits where
  orders : IntervalBudget
  rows : IntervalBudget

variable (pm : PolyBound m) (pq : PolyBound q) (J : Limits)

def census (d : Target.Selectors m q) (J : Limits) : PublicEvent m :=
  fun z k t ↦ SplitRows.enough (q z) (height q z) k (J.orders.amount z) (J.rows.amount z)
    (d z).2.2.1 t

def paid (d : Target.Selectors m q) (J : Limits) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    TracePlan.CheckedOld (Varying.positive q z) k (d z).2.2.1 t → census d J z k t

def safe (d : Target.Selectors m q) (J : Limits) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t → census d J z k t

include pm pq in
theorem rate_poly : PolyBound (fun z ↦
    SplitRows.rate (m z) (q z) (height q z) (J.orders.amount z) (J.rows.amount z)) :=
  J.orders.poly.mul ((pm.add (PolyBound.const 2)).mul (Admission.premium_poly pm pq
    ((poly_height pq).add (PolyBound.const 1)) J.rows.poly))

noncomputable def refs (pm : PolyBound m) (pq : PolyBound q) (J : Limits) : References m q :=
  ⟨_,(rate_poly pm pq J).mul (Admission.length_poly pm pq (poly_height pq)),
    fun z _ ↦ SplitRows.book (m z) (q z) (height q z) (J.orders.pos z) (J.rows.pos z)⟩

theorem covered (d : Target.Selectors m q) (yes : census d J z k t) :
    Replay.Nearby.Near ((refs pm pq J).table z k) k 0 (d z).2.2.1 t :=
  SplitRows.near (Varying.positive q z) (J.orders.pos z) (J.rows.pos z) yes

include pm pq in
theorem common (d : Target.Selectors m q) : Admission.Common d (census d J) := by
  apply (Admission.common_iff pm pq).mpr
  exact ⟨refs pm pq J,fun _ _ _ _ _ need ↦
    (Attention.covered_iff (C := refs pm pq J) (d := d) need.2.1).mp
      (covered pm pq J d need.1)⟩

theorem between (d : Target.Selectors m q) :
    BetweenEvents q (overdue d) ((refs pm pq J).pending noEdit d) (exceptFor (paid d J)) := by
  apply Admission.all_iff.mp
  rintro z k _ _ t ⟨yes,_,hit,wallet,old⟩
  exact covered pm pq J d (yes ⟨hit,wallet⟩ old)

theorem paid_sub (d : Target.Selectors m q) :
    RealSub q (exceptFor (paid d J)) (exceptFor (safe d J)) :=
  fun _ _ _ _ _ _ bad yes ↦ bad fun hit _ ↦ yes hit

theorem late_sub (d : Target.Selectors m q) :
    RealSub q (overdue d) (exceptFor (safe d J)) := by
  intro z k pos _ t run late yes
  have no := (denied_overdue d z k pos t run.log).mpr late
  exact no.2 (SplitRows.checked run no.1 (yes ⟨no.1,Participation.denied_not_free no⟩))

end Prefixes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
