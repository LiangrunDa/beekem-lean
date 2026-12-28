module

public import Proofs.BeeKEM.Security.SelectLevelsLayerCutsBooks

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

def localChoice (d : Target.Selectors m q) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦
    ∃ (α : Type) (_ : Fintype α) (_ : Nonempty α)
      (F : α → Replay.Mixed.Seed (m z) (q z) (height q z)),
      invariant F ∧ Density.Dense F (J.amount z) k 0 (d z).2.2.1 t

def billed (d : Target.Selectors m q) (J : IntervalBudget) : PublicEvent m :=
  fun z k t ↦ LayerCuts.charge (Varying.positive q z) k (d z).2.2.1 t ≤ J.amount z

def few (d : Target.Selectors m q) (H : IntervalBudget) : PublicEvent m :=
  fun z _ t ↦ (q z+1)^LayerCuts.excess (Varying.positive q z) (d z).2.2.1 t ≤ H.amount z

def individual (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ J, onEligible d p (localChoice d J)

def uniform (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ J, onEligible d p (present d J)

def limited (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ J, onEligible d p (billed d J)

def moderate (d : Target.Selectors m q) (p : PublicEvent m) :=
  ∃ H, onEligible d p (few d H)

theorem moderate_of_bound (pq : PolyBound q) (r : Nat)
    (small : onEligible d p fun z _ t ↦ LayerCuts.excess (Varying.positive q z) (d z).2.2.1 t ≤ r) :
    moderate d p :=
  ⟨⟨_,Phase.Learning.BatchFit.Many.Meter.pow_poly (pq.add (PolyBound.const 1)) r,
     fun _ ↦ Nat.pow_pos (Nat.succ_pos _)⟩,
    fun z k pos le t need ↦ Nat.pow_le_pow_right (Nat.succ_pos _) (small z k pos le t need)⟩

theorem uniform.individual (yes : uniform d p) : individual d p := by
  obtain ⟨J,all⟩ := yes
  exact ⟨J,fun z k pos le t need ↦ ⟨LayerCuts.Space (m z) (q z) (height q z),
    inferInstance,inferInstance,_,LayerCuts.invariant_seed _ _ _,all z k pos le t need⟩⟩

theorem individual.limited (yes : individual d p) : limited d p := by
  obtain ⟨J,all⟩ := yes
  refine ⟨J,fun z k pos le t need ↦ ?_⟩
  obtain ⟨α,inst,live,F,sym,hit⟩ := all z k pos le t need
  exact LayerCuts.dense_le sym need.2.1 hit

def combine (J H : IntervalBudget) := Prefixes.multiply J H.poly H.pos

theorem pay (J H : IntervalBudget) (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k (d z).2.2.1.val t)
    (old : TracePlan.CheckedOld (Varying.positive q z) k (d z).2.2.1 t)
    (yes : billed d J z k t) (small : few d H z k t) :
    affordable d (combine J H) z k t := by
  have good := Retention.mandatory (Varying.positive q z) ((run.checked hit).mpr old)
  exact ⟨_,_,good,LayerCuts.base_inside good,(LayerCuts.cost_dual (Varying.positive q z) good).trans
    (Nat.mul_le_mul yes small)⟩

theorem limited.uniform (pq : PolyBound q) (size : moderate d p) (yes : limited d p) :
    uniform d p := by
  obtain ⟨J,all⟩ := yes
  obtain ⟨H,low⟩ := size
  exact ⟨scale pq (combine J H),fun z k pos le t need ↦ afford pq _ d
    (pay J H need.2.1 need.2.2.1 need.2.2.2.2 (all z k pos le t need) (low z k pos le t need))⟩

theorem cost_iff (pq : PolyBound q) (size : moderate d p) : uniform d p ↔ limited d p :=
  ⟨fun yes ↦ yes.individual.limited,limited.uniform pq size⟩

theorem individual_iff (pq : PolyBound q) (size : moderate d p) :
    individual d p ↔ uniform d p :=
  ⟨fun yes ↦ yes.limited.uniform pq size,uniform.individual⟩

theorem uniform.common (pm : PolyBound m) (pq : PolyBound q) (yes : uniform d p) :
    Admission.Common d p := by
  obtain ⟨J,all⟩ := yes
  apply (Admission.common_iff pm pq).mpr
  exact ⟨refs pm pq J,fun z k pos le t need ↦
    (Attention.covered_iff (C := refs pm pq J) (d := d) need.2.1).mp
      (near pm pq J d (all z k pos le t need))⟩

theorem individual.common (pm : PolyBound m) (pq : PolyBound q) (size : moderate d p)
    (yes : individual d p) : Admission.Common d p :=
  ((individual_iff pq size).mp yes).common pm pq

end LayerBooks

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
