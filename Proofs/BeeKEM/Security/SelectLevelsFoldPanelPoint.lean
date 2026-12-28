module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTapeResult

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

namespace Census

open Phase.Learning Phase.Learning.BatchFit.Prune
open Lottery.Retry (mean)
open Tally (yes portion margin)
open Joint (Pair)
variable {I : Type}

namespace Panel

open Adaptive (Encoder)
open Adaptive.CommonBits (BitsAt Pattern)
open PartialCover (Directory)

variable {N w b d : Nat} {Y : I → Pair M} {a : Transcript (User M) → Prop}
    {C : Fin w → Encoder M Q N} {t : Transcript (User M)} {i : Slot Q}

abbrev Vertex (I : Type) (Q : Nat) := I × Slot Q × Slot Q

def obstruction (p : 0 < u) (Q k : Nat) (t : Transcript (User M)) :=
  ∃ i : Slot Q, Screen.Accept k i.val t ∧ Native.present u i t ∧ ¬ Cuts.Full p k i t

def wanted (Y : I → Pair M) (a : Transcript (User M) → Prop)
    (p : 0 < u) (k : Nat) (x : Vertex I Q) :=
  let t := Y x.1 false
  a t ∧ ¬ obstruction p Q k t ∧ Screen.Accept k x.2.2.val t ∧
    Screen.Marked x.2.2.val (record x.2.1.val t)

def inspected (D : Encoder M Q N) (t : Transcript (User M)) : Encoder M Q N where
  initial := D.initial
  run _ := D.run t
  past _ _ _ _ := rfl

def demand (Y : I → Pair M) (p : 0 < u) (k : Nat) (C : Fin w → Encoder M Q N)
    (x : Vertex I Q) : Pattern N w := fun j ↦
  let t := Y x.1 false
  let D := inspected (C j) (record x.2.1.val t)
  (D.invert p k x.2.2 t,D.keep p k x.2.2 t)

theorem demand_iff (C : Fin w → Encoder M Q N) (x : Vertex I Q)
    (run : Replay.RealLog Q p k (Y x.1 false))
    (hit : Screen.Accept k x.2.2.val (Y x.1 false)) (T : BitsAt N) :
    Adaptive.CommonBits.serves (demand Y p k C) T x ↔
      ∃ j, Covers (((C j).policy x.2.2 T).atLog (record x.2.1.val (Y x.1 false)))
        p k x.2.2 (Y x.1 false) :=
  exists_congr fun j ↦
    ((inspected (C j) (record x.2.1.val (Y x.1 false))).covered_iff p k x.2.2 T
      (Y x.1 false) run hit).symm

theorem obstructed (run : Replay.RealLog Q p k t) (D : Plan M Q c)
    (bad : obstruction p Q k t) : D.rest p k t := by
  obtain ⟨i,hit,found,denied⟩ := bad
  obtain ⟨s,mark⟩ := Typical.Balance.Coverage.at_request run hit.2
  exact ⟨i,hit,s,mark,found,fun ⟨_,yes⟩ ↦ denied (Cuts.full_of_cover run hit yes)⟩

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
