module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPoolBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

open Native.Pricing (Board)
open CountTests (Boards)

namespace Groups

variable {g : Score m} {R : Nat → Nat} {ε : Nat → ℝ≥0∞}

abbrev Limits := Nat → Nat → Nat

variable (F : Spot.Test m q) (L : Limits)

def inside : PublicEvent m := fun z k t ↦
  FinalTests.event F z k t ∧ Price.under q z k (L z k) t

def rest : PublicEvent m := fun z k t ↦
  FinalTests.event F z k t ∧ ¬ Price.under q z k (L z k) t

def cut (pm : PolyBound m) (pq : PolyBound q) : Spot.Test m q where
  run z k t :=
    let pass := F.run z k t
    let test := Native.Pricing.check (fun _ ↦ Cuts.Rule.under (m z) (q z) (L z k))
      (Varying.positive q z) k t
    ⟨pass.value && test.value,pass.steps+test.steps+1⟩
  cheap := by
    obtain ⟨_,poly,steps⟩ := F.cheap
    refine ⟨_,(poly.add (Native.Pricing.fee_poly pm pq (poly_height pq))).add
      (PolyBound.const 1),?_⟩
    exact fun z k pos t len views ↦ Nat.add_le_add_right (Nat.add_le_add
      (steps z k pos t len views) (Native.Pricing.check_steps _ _ _ t len views)) _

variable (pm : PolyBound m) (pq : PolyBound q)

theorem cut_event : FinalTests.event (cut F L pm pq) = inside F L := by
  funext z k t
  unfold inside FinalTests.event
  rw [← Price.accepts_eq,← scored_check]
  simp only [EndFilter.scored,cut,Bool.and_eq_true]
  exact propext (by tauto)

theorem cut_pays (le : L z k ≤ z^(R z)) :
    Pays q z k (z^(R z)) ((cut F L pm pq).run z k) := by
  intro t run pass i hit
  have test := (Bool.and_eq_true _ _).mp pass
  exact valid_pays (Price.valid (q := q) (k := k) (m z) le) run test.2 hit

variable (d : Target.Selectors m q) (G : Grouping m q)

theorem part (add : Additive (g z k)) (j : Fin (G.size z)) :
    component d (FinalTests.event F) G g z k j =
      component d (inside F L) G g z k j + component d (rest F L) G g z k j := by
  unfold component
  rw [← add.2 _ _ (fun _ h a ↦ h.1.2 a.1.2)]
  congr 1
  funext t
  simp only [inside,rest]
  exact propext (by tauto)

theorem change (add : Additive (g z k)) :
    |variation d (FinalTests.event F) G g z k - variation d (rest F L) G g z k| ≤
      |variation d (inside F L) G g z k| := by
  unfold variation
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum ?_).trans (le_abs_self _))
  intro j _
  exact (abs_abs_sub_abs_le_abs_sub ..).trans_eq
    (by rw [part F L d G add j,add_sub_cancel_right])

end Groups

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
