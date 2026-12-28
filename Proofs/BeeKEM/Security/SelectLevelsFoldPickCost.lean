module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPickGate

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

namespace Choice

open Finset
variable {u l : Nat} {p : 0 < u} {tag : Partition M Q l}
    {B : Fin l → Menu M Q c}

def charge (m q h c : Nat) :=
  let tab := c*(c+(m+q+6)+3)+2
  let row := scanBound (q+1) 8 + (tab + Native.fee m q h c + 2) + 6
  scanBound (q+1) ((c+2*c+2)+row)

theorem charge_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L) :
    PolyBound (fun z ↦ charge (m z) (q z) (h z) (L z)) :=
  let n := pq.add (PolyBound.const 1)
  let slot := (pl.add ((pm.add pq).add (PolyBound.const 6))).add (PolyBound.const 3)
  let tab := (pl.mul slot).add (PolyBound.const 2)
  let check := (tab.add (Native.fee_poly pm pq ph pl)).add (PolyBound.const 2)
  let row := ((scan_poly n (PolyBound.const 8)).add check).add (PolyBound.const 6)
  scan_poly n (((pl.add ((PolyBound.const 2).mul pl)).add (PolyBound.const 2)).add row)

variable {C : Classifier tag} (width : l ≤ c) (read : C.Within c)
    (B : Fin l → Menu M Q c) (p : 0 < u) (k : Nat)
    (t : Transcript (User M)) (len : t.log.length ≤ Q+1) (views : ViewBound t.log (Q+1))

include width read len views

theorem lookup_steps (r : Slot Q) : (lookup C B t r).steps ≤ c+2*c+2 := by
  let j := C.run r t
  have tab := (Cost.Pool.lookup_steps j.value.val (List.ofFn B)).trans
    (Nat.mul_le_mul_left 2 (j.value.isLt.trans_le width))
  exact Nat.add_le_add_right (Nat.add_le_add (read r t len views) tab) _

theorem steps : (gate C B p k t).steps ≤ charge M Q u c :=
  Cost.every_steps List.length_finRange.le fun r _ ↦ Nat.add_le_add
    (lookup_steps width read B t len views r) (Nat.add_le_add_right
      (Nat.add_le_add (Cost.scan_mono len le_rfl)
        (at_steps _ p k _ ((Survives.Position.length r.val t).trans_le len)
          (Survives.Position.views _ views))) 6)

omit width read len views in
theorem certified {tag : Partition (m z) (q z) l} (C : Classifier tag) (width : l ≤ c)
    (B : Fin l → Menu (m z) (q z) c) (F : EndFilter.Test (User (m z)))
    {h : Nat} (le : combined c ≤ h) :
    supported m q z k h (joint F (gate C B (Varying.positive q z) k)) :=
  ⟨Recovery.pad le (pack B width),fun t run hit pass ↦ coverage C B _ k t width run hit
    ((Bool.and_eq_true _ _).mp pass).2⟩

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
