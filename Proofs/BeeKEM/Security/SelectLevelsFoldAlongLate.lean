module

public import Proofs.BeeKEM.Security.SelectLevelsFoldAlongRuns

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

def after (N : Nat) (u : Many.Test m q) : Many.Test m q :=
  fun z k i t ↦ N ≤ z → u z k i t

theorem after_image (N : Nat) (u : Many.Test m q) :
    Output.Sub (image (after N (core u))) u := by
  refine ⟨N,?_⟩
  rintro z k late _ _ i y run hit ⟨t,follow,_,ok⟩
  exact ok late run follow hit

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

def FlexLate (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (u : Many.Test m q) (s : Schedule q) (T : Tagged P bits m q σ r) :=
  ∃ N, FlexRuns hh S (after N u) s T

theorem FlexRuns.late (good : FlexRuns hh S u s T) : FlexLate hh S u s T :=
  ⟨0,fun z j x w ξ i hit _ ↦ good z j x w ξ i hit⟩

theorem FlexLate.mono (good : FlexLate hh S u s T) (more : Output.Sub u v) :
    FlexLate hh S v s T := by
  obtain ⟨N,hit⟩ := good
  obtain ⟨M,imp⟩ := more
  refine ⟨max M N,?_⟩
  intro z j x w ξ t i yes late
  apply imp ((le_max_left _ _).trans late) (s.pos z) (s.cap z) _ yes
    (hit z j x w ξ i yes ((le_max_right _ _).trans late))
  exact Replay.Script.derived (Varying.positive q z) (Family.space q z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    (Derived.transform (S.enc z) (S.decode z)) _ (x,ξ) w _
    (Actor.tagged_limit (fix T j) z (Derived.tags x))

def RawLate (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (u : Many.Test m q) (s : Schedule q) (A : Phase.Private.Original P bits m σ r) :=
  ∃ N, RawRuns hh S (after N u) s A

theorem RawRuns.late (good : RawRuns hh S u s A) : RawLate hh S u s A :=
  ⟨0,fun z j x w ξ i hit _ ↦ good z j x w ξ i hit⟩

theorem RawLate.mono (good : RawLate hh S u s A) (more : Output.Sub u v) :
    RawLate hh S v s A := by
  obtain ⟨N,hit⟩ := good
  obtain ⟨M,imp⟩ := more
  refine ⟨max M N,?_⟩
  intro z j x w ξ t i yes late
  apply imp ((le_max_left _ _).trans late) (s.pos z) (s.cap z) _ yes
    (hit z j x w ξ i yes ((le_max_right _ _).trans late))
  exact Replay.Script.derived (Varying.positive q z) (Family.space q z)
    (generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z))
    Data.unchanged _ (x,ξ) w _
    (Actor.originals_limit q (fix A j) z)

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
