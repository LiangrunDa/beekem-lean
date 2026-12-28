module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeLimit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

namespace Escape

open Folded
open RunBook (price history)
open RunBook.Repair (wrong)
open LeafChoice (exposed)

variable {W : Law m} {d : Target.Selectors m q} {p v : PublicEvent m}
    {R : Nat → Nat} {z k : Nat} {t : Transcript (User (m z))}

variable (pm : PolyBound m) (pq : PolyBound q)
    (B : Nat → Rules m q) (D : Nat → Source m q)

include pm pq

theorem detectable_iff :
    Reach.Detectable W d ↔ ∀ p : PublicEvent m, Core B D W d p → UniformSmall (mass q W p) := by
  constructor
  · intro yes r h
    have diff := scatter pq h.1
    exact yes _ diff.1 diff.2
  intro all r eligible rare
  obtain ⟨u,tiny,ok⟩ := core pm pq B D (diffuse pm pq (d := d) (W := W) (p := r)
    ⟨eligible,rare⟩)
  refine (tiny.add (all _ ok)).mono fun z k _ ↦ ?_
  let j := clipped q z k
  exact ((W z j).split (r z j) (u z j)).le

theorem visible_iff {cost : PublicEvent m → Nat → Nat → ℝ≥0∞}
    (cmp : Compares q bits W cost) :
    Reach.Visible bits d cost ↔ ∀ p : PublicEvent m, Core B D W d p → SmallOn bits (cost p) := by
  rw [Reach.visible_iff cmp,detectable_iff pm pq B D]
  exact forall_congr' fun _ ↦ imp_congr_right fun _ ↦ cmp.small

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
