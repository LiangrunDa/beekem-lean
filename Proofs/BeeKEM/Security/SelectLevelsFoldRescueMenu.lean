module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRescueCost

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

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Recovery

open Attention (Law mass)
open ByRequest
open Share (Point weighted Thin)
open Finset
variable {W : Law m} {R : Nat → Nat} {d : Nat} {ε : Nat → ℝ≥0∞}

def capacity (q c : Nat) := (2*(c*c)+1) + (q+1+c*c)

def size (q : Nat → Nat) (z d : Nat) := capacity (q z) (z^d)

theorem left : c ≤ capacity Q c := by
  by_cases zero : c = 0
  · exact zero ▸ Nat.zero_le _
  have le := Nat.le_mul_of_pos_right c (Nat.pos_of_ne_zero zero)
  unfold capacity
  omega

theorem capacity_poly (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (fun z ↦ capacity (q z) (L z)) :=
  (((PolyBound.const 2).mul (pl.mul pl)).add (PolyBound.const 1)).add
    ((pq.add (PolyBound.const 1)).add (pl.mul pl))

variable (W : Law m) (pq : PolyBound q) (z k d : Nat)

noncomputable def chosen : Menu (m z) (q z) (size q z d) where
  size := (Share.book W pq (d+d)).size z
  bound := by
    rw [Share.size,pow_add]
    exact Nat.le_add_right _ _
  entry := (Share.book W pq (d+d)).entry z k
  read := (Share.book W pq (d+d)).read z k
  fee := by
    intro a t len views
    have low := (Share.thinning W pq (d+d)).choose_spec.2.1 z k a t len views
    rw [Reach.budget,pow_add] at low
    exact low.trans (Nat.le_add_left ..)

def pending := Share.missedBy (Share.book W pq (d+d)) z k

def residual (t : Transcript (User (m z))) := ∃ p, pending W pq z k d (p,t)

theorem pending_thin : Thin W q (d+d) z k (pending W pq z k d) :=
  (Share.thinning W pq (d+d)).choose_spec.2.2 z k

theorem missed_eq :
    missed (chosen W pq z k d) (Varying.positive q z) k = residual W pq z k d := by
  let B := Share.book W pq (d+d)
  have eq : residual W pq z k d = Many.someSlot (uncovered B) z k := by
    rw [← Share.any_missed]
    rfl
  rw [eq]
  funext t
  apply propext
  exact exists_congr fun i ↦ and_congr Iff.rfl (uncovered_iff B i t).symm

theorem recovers (B : Menu (m z) (q z) c) {t : Transcript (User (m z))}
    (bad : residual W pq z k d t) (ok : ¬missed B (Varying.positive q z) k t) :
    ∃ p, rescues (pending W pq z k d) B k (p,t) := by
  obtain ⟨p,no⟩ := bad
  obtain ⟨yes,i,mark,present,_⟩ := (Share.missed_iff (Share.book W pq (d+d)) p t).mp no
  have pass : (gate B (Varying.positive q z) k t).value = true :=
    of_not_not fun fail ↦ ok ((missed_iff ..).mpr ⟨yes,fail⟩)
  simp only [gate,Cost.every_true,List.mem_finRange,forall_const,atRecord,Adaptive.table_value,
    Native.checked,Native.All] at pass
  obtain ⟨a,hit⟩ := pass p i mark present
  exact ⟨p,no,a,i,mark,hit⟩

end Recovery

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
