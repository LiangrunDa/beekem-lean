module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsIndividual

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

namespace LayerBooks

open LayerCuts (seed rate fits charge excess invariant)
open Attention (noEdit)
open Prefixes (onEligible)

variable {d : Target.Selectors m q} {p : PublicEvent m} {z k : Nat}
    {t : Transcript (User (m z))}

def paid (d : Target.Selectors m q) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t →
    TracePlan.CheckedOld (Varying.positive q z) k (d z).2.2.1 t → present d J z k t

def safe (d : Target.Selectors m q) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t → present d J z k t

def variableChoice (d : Target.Selectors m q) (J H : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ Shapes.needs d z k t → localChoice d J z k t ∧ few d H z k t

def price (pm : PolyBound m) (pq : PolyBound q) (r : Nat) :=
  scale pq ⟨_,Phase.Learning.BatchFit.Many.Meter.pow_poly
    ((pm.add pq).add (PolyBound.const 2)) r,fun _ ↦ Nat.pow_pos (Nat.succ_pos _)⟩

def counts (d : Target.Selectors m q) (r : Nat) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    let hh := Varying.positive q z
    Shapes.needs d z k t → ¬ Turns.conflict hh k i t ∧
      LayerCuts.smaller (Evidence.byLog (q z) (height q z) k t)
        (LayerCuts.rows i t) (TracePlan.required hh i t) ≤ r

def snapshots (d : Target.Selectors m q) (r : Nat) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    let hh := Varying.positive q z
    Shapes.needs d z k t → ¬ Turns.conflict hh k i t ∧
      (Scan.leaks t.log).toFinset.card * k + LayerCuts.excess hh i t ≤ r

variable (pm : PolyBound m) (pq : PolyBound q) (J : IntervalBudget)

theorem between (d : Target.Selectors m q) :
    BetweenEvents q (overdue d) ((refs pm pq J).pending noEdit d) (exceptFor (paid d J)) := by
  apply Admission.all_iff.mp
  rintro z k _ _ t ⟨yes,_,hit,wallet,old⟩
  exact near pm pq J d (yes ⟨hit,wallet⟩ old)

theorem paid_sub (d : Target.Selectors m q) :
    RealSub q (exceptFor (paid d J)) (exceptFor (safe d J)) :=
  fun _ _ _ _ _ _ bad yes ↦ bad fun hit _ ↦ yes hit

theorem late_sub (d : Target.Selectors m q) :
    RealSub q (overdue d) (exceptFor (safe d J)) := by
  intro z k pos _ t run late yes
  have no := (denied_overdue d z k pos t run.log).mpr late
  have live := yes ⟨no.1,Participation.denied_not_free no⟩
  have ok := LayerCuts.symmetric_fit (LayerCuts.invariant_seed (m z) (q z) (height q z))
    run live le_rfl
  exact no.2 (LayerCuts.checked run no.1 ok)

theorem variable_sub (H : IntervalBudget) (d : Target.Selectors m q) :
    RealSub q (exceptFor (safe d (scale pq (combine J H)))) (exceptFor (variableChoice d J H)) := by
  intro z k _ _ t run bad ok
  apply bad
  intro need
  obtain ⟨⟨α,inst,live,F,sym,dense⟩,small⟩ := ok need
  have fit := LayerCuts.symmetric_fit sym run dense le_rfl
  exact afford pq _ d (pay J H run need.1 (LayerCuts.checked run need.1 fit)
    (LayerCuts.dense_le sym run dense) small)

theorem counts_sub (d : Target.Selectors m q) (r : Nat) :
    RealSub q (exceptFor (safe d (price pm pq r))) (exceptFor (counts d r)) := by
  intro z k _ _ t run bad ok
  apply bad
  intro need
  obtain ⟨clean,low⟩ := ok need
  exact LayerCuts.dense (LayerCuts.counted run need.1 clean low)

theorem snapshots_sub (d : Target.Selectors m q) (r : Nat) :
    RealSub q (exceptFor (safe d (price pm pq r))) (exceptFor (snapshots d r)) := by
  intro z k pos le t run bad ok
  apply counts_sub pm pq d r z k pos le t run bad
  intro need
  obtain ⟨clean,low⟩ := ok need
  exact ⟨clean,(LayerCuts.count_le run).trans low⟩

end LayerBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
