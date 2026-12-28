module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPanelResult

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

def Valid (q : Nat → Nat) (z k l : Nat) {n : Nat} (B : Board n (q z)) :=
  ∀ ⦃t⦄, Replay.RealLog (q z) (Varying.positive q z) k t →
    Native.Pricing.All B (Varying.positive q z) k t →
      ∀ ⦃i : Slot (q z)⦄, Screen.Accept k i.val t →
        Cuts.price (Varying.positive q z) k i t ≤ l

def accepts (q : Nat → Nat) (z k : Nat) {n : Nat} (B : Board n (q z))
    (t : Transcript (User n)) :=
  Game.Accept k true t ∧ Native.Pricing.All B (Varying.positive q z) k t

def Tables (g : Score m) (q : Nat → Nat) :=
  ∃ R, Growing R ∧ ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    ∀ B : Board (m z) (q z), Valid q z k (z^(R z)) B →
      ENNReal.ofReal |g z k (accepts q z k B)| ≤ ε z

theorem valid_pays {B : Board (m z) (q z)} {l : Nat} (ok : Valid q z k l B) :
    Pays q z k l (Native.Pricing.check B (Varying.positive q z) k) := by
  intro t run pass i hit
  have yes := (Native.Pricing.checked _ _ _ _).mp pass
  exact ⟨(yes i hit.2 (Native.present_of_hit run hit)).1,ok run yes hit⟩

theorem scored_check (q : Nat → Nat) (z k : Nat) {n : Nat} (B : Board n (q z)) :
    EndFilter.scored (Native.Pricing.check B (Varying.positive q z) k) k =
      accepts q z k B := by
  funext t
  exact propext (and_congr_right fun _ ↦ Native.Pricing.checked ..)

theorem tables {g : Score m} (pm : PolyBound m) (pq : PolyBound q)
    (all : ∀ L, PolyBound L → OnSchedules g q L) : Tables g q := by
  let fee := fun z ↦ Native.Pricing.fee (m z) (q z) (height q z)
  have pfee : PolyBound fee := Native.Pricing.fee_poly pm pq (poly_height pq)
  let limit := fun (d z : Nat) ↦ z^d
  obtain ⟨R,grow,ε,small,hi⟩ := slow_limit
    (fun d ↦ peak g q fee (limit d))
    (fun d ↦ uniform (all _ ⟨d,0,fun _ _ ↦ le_rfl⟩) pfee)
  refine ⟨R,grow,ε,small,fun z k pos cap B good ↦ ?_⟩
  rw [← scored_check]
  have cheap : Charged (q z) (fee z) (Native.Pricing.check B (Varying.positive q z) k) :=
    fun t len views ↦ (Native.Pricing.check_steps _ _ _ t len views).trans (Nat.le_succ _)
  exact (le_peak (B := fee) (L := limit (R z)) cap cheap (valid_pays good)).trans (hi z k pos)

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
