module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPickPack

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

variable (C : Classifier tag) (B : Fin l → Menu M Q c) (p : 0 < u) (k : Nat)
    (t : Transcript (User M))

def lookup (r : Slot Q) : Tick (Menu M Q c) :=
  let j := C.run r t
  let f := Cost.Pool.lookup j.value.val (List.ofFn B)
  ⟨f.value.getD (Menu.empty ..),j.steps + f.steps + 2⟩

theorem lookup_eq (r : Slot Q) : (lookup C B t r).value = B (tag r t) := by
  simp only [lookup,C.correct,Cost.Pool.lookup_value,List.getElem?_ofFn,Fin.isLt,
    dite_true,Option.getD_some]

def gate : EndFilter.Test (User M) := fun t ↦
  Cost.every (List.finRange (Q+1)) fun r ↦
    let data := lookup C B t r
    let a := atRecord data.value p k (record r.val t)
    ⟨a.value,data.steps+(scanBound t.log.length 8+a.steps+6)⟩

def missed (tag : Partition M Q l) :=
  ∃ i : Slot Q, Screen.Accept k i.val t ∧ ∃ r : Slot Q,
    Screen.Marked i.val (record r.val t) ∧ Native.present u i t ∧
      ¬ ∃ a, Covers (((B (tag r t)).entry a).atLog (record r.val t)) p k i t

theorem eval :
    (gate C B p k t).value = true ↔
      ∀ r i : Slot Q, Screen.Marked i.val (record r.val t) → Native.present u i t →
        ∃ a, Covers (((B (tag r t)).entry a).atLog (record r.val t)) p k i t := by
  simp only [gate,Cost.every_true,List.mem_finRange,forall_const,atRecord,
    Adaptive.table_value,Native.checked,Native.All]
  refine forall_congr' fun r ↦ ?_
  rw [lookup_eq C B t r]
  have sim := Survives.Position.follows r.val t
  have x : OperationTrace.Same t (record r.val t) := ⟨rfl,Phase.events sim.edits⟩
  simp only [Native.present,Covers,x.least p,x.required p,Phase.outsideWallet_iff sim.edits]

theorem missed_iff :
    missed B p k t tag ↔ Game.Accept k true t ∧ ¬(gate C B p k t).value = true := by
  rw [eval]
  constructor
  · rintro ⟨i,hit,r,mark,present,no⟩
    exact ⟨hit.1,fun yes ↦ no (yes r i mark present)⟩
  rintro ⟨ok,no⟩
  push Not at no
  obtain ⟨r,i,mark,present,fail⟩ := no
  exact ⟨i,⟨ok,(Survives.Position.follows r.val t).asked _ mark⟩,r,mark,present,
    fun ⟨a,yes⟩ ↦ fail a yes⟩

theorem rest_eq (F : EndFilter.Test (User M)) :
    rest F (gate C B p k) k = fun t ↦ EndFilter.scored F k t ∧ missed B p k t tag := by
  funext t
  simp only [missed_iff C,EndFilter.scored,rest]
  exact propext (by tauto)

theorem coverage (width : l ≤ c) (run : Replay.RealLog Q p k t) (hit : Game.Accept k true t)
    (pass : (gate C B p k t).value = true) : (pack B width).serves p k t := by
  apply supported_by_pack width tag
  exact fun r i mark ↦ (eval C B p k t).mp pass r i mark
    (Native.present_of_hit run ⟨hit,(Survives.Position.follows r.val t).asked _ mark⟩)

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
