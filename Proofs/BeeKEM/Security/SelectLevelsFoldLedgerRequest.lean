module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCertResult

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

section
variable {M Q H j c b : Nat} {x : User M} {xs : List (Query (User M))}

theorem in_slice (ask : Query.challenge x c b ∈ xs) (j : Nat) :
    ∃ p < j + xs.length, Query.challenge x c b ∈ Survives.Position.slice p j xs := by
  induction xs generalizing j with
  | nil => contradiction
  | cons a xs ih =>
    rw [List.mem_cons] at ask
    rcases ask with rfl|mem
    · refine ⟨j,by simp,?_⟩
      rw [Survives.Position.slice,List.mem_cons,windowEntry_hit]
      exact .inl ⟨rfl,le_rfl,Nat.lt_succ_self _⟩
    obtain ⟨p,lt,has⟩ := ih mem (j+1)
    exact ⟨p,by rw [List.length_cons]; omega,List.mem_cons.mpr (.inr has)⟩

theorem at_request {posH : 0 < H} {i : Slot Q} {t : Transcript (User M)}
    (run : Replay.RealLog Q posH k t) (yes : Screen.Marked i.val t) :
    ∃ p : Slot Q, Screen.Marked i.val (record p.val t) := by
  have len : t.log.length ≤ Q+1 := by
    cases run with
    | mk K e f x y w B limit room inj =>
      exact limit.length ((generate M Q H posH K e).derived f).game k w (x,y)
  obtain ⟨a,n,ask⟩ := yes.1
  obtain ⟨p,lt,has⟩ := in_slice ask 0
  rw [Nat.zero_add] at lt
  refine ⟨⟨p,lt.trans_le len⟩,⟨a,n,has⟩,?_⟩
  obtain ⟨d,up⟩ := yes.2
  exact ⟨d,(Phase.changes (Survives.Position.follows p t).edits).update.mpr up⟩

end

theorem conflict_missed (B : Policies.Rules m q) :
    RealSub q (conflict m q) (Many.someSlot (uncovered B)) := by
  rintro z k _ _ t run ⟨i,hit,found,no⟩
  obtain ⟨p,mark⟩ := at_request run hit.2
  refine ⟨i,hit,(uncovered_iff B i t).mpr ⟨p,mark,found,?_⟩⟩
  rintro ⟨a,cover⟩
  exact no (Cuts.full_of_cover run hit cover)

end Coverage

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
