module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLedgerResult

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

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

namespace Balance

variable {p : PublicEvent m}

namespace Coverage

open ByRequest (uncovered uncovered_iff)
open Survives.Position (slice)
open Phase (windowEntry_hit)

open ByRequest.Share (join combine)
open Folded
open Adaptive.Ordinal (Chart)

variable {B C : Policies.Rules m q}

theorem Serves.restrict (good : Serves B u)
    (imp : ∀ ⦃z k⦄, 1 ≤ k → k ≤ q z+2 → ∀ ⦃i : Slot (q z)⦄ ⦃t : Transcript (User (m z))⦄,
      Replay.RealLog (q z) (Varying.positive q z) k t → Screen.Accept k i.val t →
      v z k i t → Cuts.Full (Varying.positive q z) k i t → u z k i t) :
    Serves B v :=
  fun _ _ pos cap _ _ run hit yes full ↦ good pos cap run hit (imp pos cap run hit yes full) full

theorem Serves.either (left : Serves B u) (right : Serves C v) :
    Serves (join B C) (fun z k i t ↦ u z k i t ∨ v z k i t) := by
  intro z k pos cap i t run hit has full p mark
  rcases has with one|two
  · obtain ⟨a,ok⟩ := left pos cap run hit one full p mark
    refine ⟨finSumFinEquiv (.inl a),?_⟩
    simpa only [join,combine,Equiv.symm_apply_apply,Sum.elim_inl,ByRequest.Share.entry] using ok
  obtain ⟨a,ok⟩ := right pos cap run hit two full p mark
  refine ⟨finSumFinEquiv (.inr a),?_⟩
  simpa only [join,combine,Equiv.symm_apply_apply,Sum.elim_inr,ByRequest.Share.entry] using ok

theorem chart_same {M Q : Nat} (D : Chart M Q) {t y : Transcript (User M)}
    (sim : Follows t y) : D.policy.atLog y = D.policy.atLog t := by
  have same : D.policy.rows y = D.policy.rows t := by
    funext j
    change (D.row y j).value = (D.row t j).value
    rw [Bool.eq_iff_iff,D.row_iff,D.row_iff]
    simp only [Adaptive.Ordinal.count,Timing.counter,sim.dag,← Scan.mem_updates,
      Phase.updates sim.edits]
  rw [Adaptive.Policy.atLog,Adaptive.Policy.atLog,same]

def intervals (m q : Nat → Nat) (d : Nat) : Many.Test m q := fun z k i t ↦
  RunBook.price (Varying.positive q z) k i t ≤ d

variable (pm : PolyBound m) (pq : PolyBound q)

theorem static_menu (pL : PolyBound L) :
    Serves (ByRequest.Share.Paid.menu pm pq pL) (fun z k i t ↦
      Cuts.price (Varying.positive q z) k i t ≤ L z) :=
  fun _ _ _ _ _ _ run hit low full p _ ↦
    ByRequest.Share.Paid.hit pm pq pL run hit full low (record p.val _)

theorem interval_menu (d : Nat) : Serves (RunMenu.rules pm pq d) (intervals m q d) := by
  intro z k _ _ i t run hit low full p _
  obtain ⟨w,ok⟩ := (RunBook.exact_price d run hit).mpr ⟨full,low⟩
  obtain ⟨a,rfl⟩ := (RunMenu.tables (m z) (q z) d).surjective w
  refine ⟨a,?_⟩
  simp only [RunMenu.rules,chart_same _ (Survives.Position.follows p.val t)]
  exact ok

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
