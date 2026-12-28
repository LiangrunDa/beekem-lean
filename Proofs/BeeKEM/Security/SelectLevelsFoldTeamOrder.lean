module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamBox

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

namespace Counters

open RunBook.Restriction.Personal (Addr request policy preserved fit_iff)
open PairCount (traceAt)
open Twin.Rank (score sample_iff)
open Branching (fits)
variable {U : I → Transcript (User M)} {e : Nat} {allHits : Bool}
    {B₁ : Fin l → Addr M Q → Bool} {D₁ : Finset (Addr M Q → Bool)}

namespace Groups

open RunBook.Restriction
open Branching.Removal (Solves)
open TracePlan (LocalPeers members people)
variable {good : Slot Q → Transcript (User M) → Prop}

def inside (axis : Fin d → User M → Nat) (k : Nat) (i : Slot Q) (t : Transcript (User M)) :=
  ∀ c, hull axis (watch i t) c → aged k i t c

theorem inside_iff (axis : Fin d → User M → Nat)
    (run : Replay.RealLog Q p k t) (hit : Screen.Accept k i.val t)
    (vis : LocalPeers i t) :
    inside axis k i t ↔
      ∀ c, (∀ j, ∃ b ∈ members i t, axis j c ≤ axis j b) →
        ∀ s, Query.compromise c s ∈ t.log →
          k ≤ Scan.later t.log s c (PrefixClock.cut t i c s) := by
  simp only [inside,hull,watch_iff run hit vis,aged]

theorem box_catalog (axis : Fin d → User M → Nat) :
    Catalog p k i (inside axis k i) ((M+2)^d) := by
  classical
  obtain ⟨D,size,use⟩ := hull_tables axis
  refine ⟨D.image (fun f (a : Addr M Q) ↦ f a.1),card_image_le.trans ?_,?_⟩
  · simpa only [User,Fintype.card_fin] using size
  intro t run hit ok
  obtain ⟨f,mem,test⟩ := use (watch i t)
  refine ⟨_,mem_image_of_mem _ mem,(Personal.account_iff run hit f).mpr ⟨?_,?_⟩⟩
  · exact fun b h ↦ (test b).mpr (fun _ ↦ ⟨b,watch_of_active run hit h,le_rfl⟩)
  intro c late
  have off : f c ≠ true := fun on ↦ aged_iff.mp (ok c ((test c).mp on)) late
  exact Bool.eq_false_iff.mpr off

def ordered (tag : User M → Fin d) (r : User M → Nat) (k : Nat) (i : Slot Q)
    (t : Transcript (User M)) :=
  ∀ b, watch i t b → ∀ c, tag b = tag c → r c ≤ r b → aged k i t c

theorem ordered_catalog (tag : User M → Fin d) (r : User M → Nat) :
    Catalog p k i (ordered tag r k i) ((M+2)^d) := by
  let axis := fun j b ↦ if tag b = j then r b + 1 else 0
  refine (box_catalog axis).weaken ?_ le_rfl
  intro t _ _ ok c covered
  obtain ⟨b,h,le⟩ := covered (tag c)
  simp only [axis,ite_true] at le
  split at le
  · exact ok b h c (by assumption) (Nat.le_of_succ_le_succ le)
  omega

end Groups

end Counters

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
