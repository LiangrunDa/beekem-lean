module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsIndividual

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

namespace HistBooks

open Histograms (pool choice fits bill)
open Attention (noEdit)
open Prefixes (onEligible)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

def paid (d : Target.Selectors m q) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    TracePlan.CheckedOld (Varying.positive q z) k (d z).2.2.1 t → affordable d J z k t

def safe (d : Target.Selectors m q) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t → affordable d J z k t

def bounded (d : Target.Selectors m q) (a r : Nat) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    choice (height q z) a (J.amount z) k (d z).2.2.1 t ∧
    (Strata.above (Varying.positive q z) (d z).2.2.1 t a).card ≤ r

variable (pm : PolyBound m) (pq : PolyBound q) (J : IntervalBudget)

theorem between (d : Target.Selectors m q) :
    BetweenEvents q (overdue d) ((refs pm pq (scale pq J)).pending noEdit d)
      (exceptFor (paid d J)) := by
  apply Admission.all_iff.mp
  rintro z k _ _ t ⟨yes,run,hit,wallet,old⟩
  exact near pm pq (scale pq J) d (afford pq J d run (yes ⟨hit,wallet⟩ old))

theorem paid_sub (d : Target.Selectors m q) :
    RealSub q (exceptFor (paid d J)) (exceptFor (safe d J)) :=
  fun _ _ _ _ _ _ bad yes ↦ bad fun hit _ ↦ yes hit

theorem late_sub (d : Target.Selectors m q) :
    RealSub q (overdue d) (exceptFor (safe d J)) := by
  intro z k pos _ t run late yes
  have no := (denied_overdue d z k pos t run.log).mpr late
  exact no.2 (Histograms.fits_checked run no.1 (yes ⟨no.1,Participation.denied_not_free no⟩))

theorem bounded_sub (d : Target.Selectors m q) (a r : Nat) :
    RealSub q (exceptFor (safe d (fixed pm pq a r J))) (exceptFor (bounded d a r J)) := by
  intro z k _ _ t _ bad ok
  exact bad fun need ↦ Histograms.fits_of_bound (ok need).1 (ok need).2 le_rfl

include pm pq in
theorem moderate_of_bound (a r : Nat)
    (low : onEligible d p fun z _ t ↦
      (Strata.above (Varying.positive q z) (d z).2.2.1 t a).card ≤ r) :
    moderate d p := by
  let one : IntervalBudget := ⟨_,PolyBound.const 1,fun _ ↦ Nat.one_pos⟩
  refine ⟨fixed pm pq a r one,fun z k pos le t need ↦ ⟨a,?_⟩⟩
  change bill _ _ _ _ ≤ Histograms.price (m z) (q z) (height q z) a r * 1
  rw [mul_one]
  unfold bill Histograms.price
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (low z k pos le t need))

end HistBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
