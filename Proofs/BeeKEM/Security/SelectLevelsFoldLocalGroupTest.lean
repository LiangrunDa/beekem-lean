module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReceiptResult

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
open EndFilter (scored)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

def joint (F H : EndFilter.Test (User M)) : EndFilter.Test (User M) := fun t ↦
  ⟨(F t).value && (H t).value,(F t).steps+(H t).steps+1⟩

def select (F H : EndFilter.Test (User M)) (C : Classifier part) (i : Slot Q)
    (sign : Fin n → Bool) (b : Bool) : EndFilter.Test (User M) := fun t ↦
  let pass := joint F H t
  let j := C.run i t
  let r := Cost.Pool.lookup j.value.val (List.ofFn sign)
  ⟨pass.value && (r.value.getD false == b),pass.steps + j.steps + r.steps + 4⟩

theorem select_eq (C : Classifier part) (i : Slot Q) (sign : Fin n → Bool)
    (b : Bool) (t : Transcript (User M)) :
    (select F H C i sign b t).value = true ↔
      (joint F H t).value = true ∧ sign (part i t) = b := by
  simp only [select,C.correct,Cost.Pool.lookup_value,List.getElem?_ofFn,
    Fin.isLt,dite_true,Option.getD_some,Bool.and_eq_true,beq_iff_eq]

def charge (c : Nat) := (c+1+(c+1)+1) + c + 2*c + 4

theorem charge_poly (p : PolyBound L) : PolyBound (fun z ↦ charge (L z)) :=
  (((((p.add (PolyBound.const 1)).add (p.add (PolyBound.const 1))).add
    (PolyBound.const 1)).add p).add ((PolyBound.const 2).mul p)).add (PolyBound.const 4)

theorem pays {C : Classifier part} (width : n ≤ c) (read : C.Within c)
    (left : Charged Q c F) (right : Charged Q c H)
    (i : Slot Q) (sign : Fin n → Bool) (b : Bool) :
    Charged Q (charge c) (select F H C i sign b) := by
  intro t len views
  let j := C.run i t
  have table := (Cost.Pool.lookup_steps j.value.val (List.ofFn sign)).trans
    (Nat.mul_le_mul_left 2 (j.value.isLt.trans_le width))
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add_right (Nat.add_le_add (left t len views) (right t len views)) _)
    (read i t len views)) table) _).trans (Nat.le_succ _)

theorem serves {F H : EndFilter.Test (User (m z))} {part : Partition (m z) (q z) n}
    (C : Classifier part) (i : Slot (q z)) (sign : Fin n → Bool) (b : Bool)
    (ok : supported m q z k c (joint F H)) :
    supported m q z k c (select F H C i sign b) := by
  obtain ⟨B,good⟩ := ok
  exact ⟨B,fun _ run hit yes ↦ good run hit ((select_eq C i sign b _).mp yes).1⟩

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
