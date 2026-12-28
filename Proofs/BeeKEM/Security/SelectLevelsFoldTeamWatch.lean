module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTeamIdeal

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

def watch (i : Slot Q) (t : Transcript (User M)) (b : User M) :=
  b ∈ people i t ∧ (LocalPeers i t → b ∈ members i t)

def aged (k : Nat) (i : Slot Q) (t : Transcript (User M)) (b : User M) :=
  ∀ s, Query.compromise b s ∈ t.log →
    k ≤ Scan.later t.log s b (PrefixClock.cut t i b s)

variable {x : User M}

theorem aged_iff : aged k i t x ↔ ¬ Personal.overdue k i t x := by
  simp only [aged,Personal.overdue,not_exists,not_and,not_lt]

theorem watch_of_active (run : Replay.RealLog Q p k t) (hit : Screen.Accept k i.val t)
    (yes : Personal.active p i t x) : watch i t x :=
  ⟨Personal.active_people run hit.2.2 yes,
    fun vis ↦ (Personal.active_iff run hit.2.2 vis).mp yes⟩

theorem watch_iff (run : Replay.RealLog Q p k t) (hit : Screen.Accept k i.val t)
    (vis : LocalPeers i t) : watch i t x ↔ x ∈ members i t :=
  ⟨fun h ↦ h.2 vis,fun h ↦ watch_of_active run hit (Personal.member_active run hit.2.2 h)⟩

def checks (G : User M → User M → Prop) (k : Nat) (i : Slot Q) (t : Transcript (User M)) :=
  ∀ b, watch i t b → ∀ c, ¬ G b c → aged k i t c

theorem catalog (G : User M → User M → Prop) (ok : Solves G l) :
    Catalog p k i (checks G k i) l := by
  apply from_graph
  apply ok.mono _ le_rfl
  rintro b c ⟨t,run,hit,req,yes,no⟩
  exact by_contra fun out ↦ aged_iff.mp (req b (watch_of_active run hit yes) c out) no

def colors (tag : User M → Fin d) (k : Nat) (i : Slot Q) (t : Transcript (User M)) :=
  ∀ b, watch i t b → ∀ c, tag b = tag c → aged k i t c

theorem color_catalog (tag : User M → Fin d) :
    Catalog p k i (colors tag k i) (2^d) := by
  let G := fun b c ↦ tag b ≠ tag c
  refine (catalog G (Branching.Removal.finite_colors tag (fun _ _ h ↦ h))).weaken ?_ le_rfl
  exact fun _ _ _ ok b h c no ↦ ok b h c (not_not.mp no)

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
