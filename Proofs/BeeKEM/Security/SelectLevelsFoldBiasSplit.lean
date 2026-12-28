module

public import Proofs.BeeKEM.Security.SelectLevelsFoldUsualResult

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

def conflict (m q : Nat → Nat) := Many.someSlot (CountTests.denied m q)

def excess (m q L : Nat → Nat) : PublicEvent m :=
  fun z k t ↦ Many.someSlot (CountTests.residual m q L) z k t ∧ ¬ conflict m q z k t

def outside (u : Many.Test m q) : Many.Test m q :=
  fun z k i t ↦ conflict m q z k t ∨ u z k i t

theorem separate (m q L : Nat → Nat) (z k : Nat) :
    Many.someSlot (CountTests.residual m q L) z k =
      fun t ↦ conflict m q z k t ∨ excess m q L z k t := by
  funext t
  apply propext
  constructor
  · intro hit
    by_cases yes : conflict m q z k t
    · exact .inl yes
    exact .inr ⟨hit,yes⟩
  rintro (⟨i,hit,no⟩|⟨yes,_⟩)
  · exact ⟨i,hit,.inl no⟩
  exact yes

theorem apart (m q L : Nat → Nat) (z k : Nat) :
    ∀ t, conflict m q z k t → ¬ excess m q L z k t :=
  fun _ hit more ↦ more.2 hit

theorem fits_here {i : Slot (q z)} {t : Transcript (User (m z))}
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (hit : Screen.Accept k i.val t) (no : ¬ conflict m q z k t) :
    Cuts.Full (Varying.positive q z) k i t :=
  of_not_not (fun miss ↦ no ⟨i,hit,Native.present_of_hit run hit,miss⟩)

theorem excess_iff (m q L : Nat → Nat) :
    RealIff q (excess m q L) (Many.someSlot (notAt (outside (paid m q L)))) := by
  intro z k pos cap t run
  constructor
  · rintro ⟨has,no⟩
    obtain ⟨i,hit,notPaid⟩ := unpaid m q L z k pos cap t run has
    exact ⟨i,hit,fun yes ↦ yes.elim no notPaid⟩
  rintro ⟨i,hit,bad⟩
  have no : ¬ conflict m q z k t := fun yes ↦ bad (.inl yes)
  have full := fits_here run hit no
  have bound := (Cuts.total_le run hit full).trans (Density.touched_bound run hit)
  exact ⟨⟨i,hit,.inr ⟨Native.present_of_hit run hit,full,bound,
    lt_of_not_ge fun le ↦ bad (.inr ⟨full,le⟩)⟩⟩,no⟩

theorem mass_eq (real : Actual W q) (L : Nat → Nat) {z k : Nat} (pos : 1 ≤ k) :
    mass q W (excess m q L) z k = error W (outside (paid m q L)) z k := by
  have eq := excess_iff m q L
  apply le_antisymm
  · exact real (fun z k hk cap t run ↦ (eq z k hk cap t run).mp)
      (clipped_pos q z pos) (clipped_le q z k)
  exact real (fun z k hk cap t run ↦ (eq z k hk cap t run).mpr)
    (clipped_pos q z pos) (clipped_le q z k)

end Balance

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
