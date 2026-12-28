module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLocalGroupGate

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

variable {u : Nat} {p : 0 < u}

def bill (m q h c : Nat) :=
  let tab := c*(c+(m+q+6)+3)+2
  scanBound (q+1) (scanBound (q+1) 8 + (tab + Native.fee m q h c + 2) + 6)

theorem bill_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L) :
    PolyBound (fun z ↦ bill (m z) (q z) (h z) (L z)) :=
  let n := pq.add (PolyBound.const 1)
  let slot := (pl.add ((pm.add pq).add (PolyBound.const 6))).add (PolyBound.const 3)
  let tab := (pl.mul slot).add (PolyBound.const 2)
  let check := (tab.add (Native.fee_poly pm pq ph pl)).add (PolyBound.const 2)
  scan_poly n (((scan_poly n (PolyBound.const 8)).add check).add (PolyBound.const 6))

theorem fee_mono {n c : Nat} (le : n ≤ c) : Native.fee M Q u n ≤ Native.fee M Q u c := by
  apply Cost.scan_mono le_rfl
  apply Nat.add_le_add_right
  apply Nat.add_le_add_left
  exact Nat.add_le_add_right (Nat.add_le_add (Cost.scan_mono le le_rfl) (Nat.mul_le_mul_left _ le)) _

variable (B : Menu M Q c) (p : 0 < u) (k : Nat)

theorem at_steps (t : Transcript (User M)) (len : t.log.length ≤ Q+1)
    (views : ViewBound t.log (Q+1)) :
    (atRecord B p k t).steps ≤ c*(c+(M+Q+6)+3)+2 + Native.fee M Q u c + 2 := by
  have tab : (Adaptive.table B.entry t B.read).steps ≤ B.size*(c+(M+Q+6)+3)+2 :=
    Cost.Path.table_steps fun j ↦ Nat.add_le_add_right (B.fee j t len views) _
  exact Nat.add_le_add_right (Nat.add_le_add
    (tab.trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ B.bound) _))
    ((Native.check_steps _ p k t len views).trans (fee_mono B.bound))) 2

theorem gate_steps (t : Transcript (User M)) (len : t.log.length ≤ Q+1)
    (views : ViewBound t.log (Q+1)) :
    (gate B p k t).steps ≤ bill M Q u c :=
  Cost.every_steps List.length_finRange.le fun r _ ↦ Nat.add_le_add_right
    (Nat.add_le_add (Cost.scan_mono len le_rfl)
      (at_steps B p k _ ((Survives.Position.length r.val t).trans_le len)
        (Survives.Position.views _ views))) 6

theorem certified {l : Nat} (le : c ≤ l) (B : Menu (m z) (q z) c)
    (F : EndFilter.Test (User (m z))) :
    supported m q z k l (joint F (gate B (Varying.positive q z) k)) := by
  let raised : Menu (m z) (q z) l :=
    ⟨B.size,B.bound.trans le,B.entry,B.read,
      fun a t len views ↦ (B.fee a t len views).trans le⟩
  refine ⟨raised,fun t run hit yes ↦ ?_⟩
  exact (serves_iff B _ k t run hit).mp ((Bool.and_eq_true _ _).mp yes).2

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
