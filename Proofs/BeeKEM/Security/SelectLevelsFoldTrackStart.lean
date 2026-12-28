module

public import Proofs.BeeKEM.Security.SelectLevelsFoldThinResult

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

def image (u : Many.Test m q) : Many.Test m q := fun z k i y ↦
  ∃ t, Follows t y ∧ Screen.Accept k i.val t ∧ u z k i t

def Stable (u : Many.Test m q) :=
  ∀ ⦃z k⦄ {i : Slot (q z)} {t y : Transcript (User (m z))}, Follows t y →
    Screen.Accept k i.val t → Screen.Accept k i.val y → u z k i t → u z k i y

theorem Stable.projected (keep : Stable u) : Output.Sub (image u) u := by
  refine ⟨0,?_⟩
  rintro z k _ _ _ i y _ hit ⟨t,follow,old,has⟩
  exact keep follow old hit has

section
variable {Ω : Type} {V : Suite} {n lo hi Q N : Nat}
    {G : Data (User (m z)) Ω V n} {f : Transform Ω n} {x : Ω}
    {B : Veil.Player (User (m z)) V n}

def Holds (u : Many.Test m q) (z k : Nat) (G : Data (User (m z)) Ω V n)
    (f : Transform Ω n) (x : Ω) (B : Veil.Player (User (m z)) V n) (w : Nat → Bool) :=
  ∀ ξ, let t := Public.visible ((G.derived f).game.run B k w (x,ξ))
       ∀ i : Slot (q z), Screen.Accept k i.val t → u z k i t

def Runs (u : Many.Test m q) (z k : Nat) (G : Data (User (m z)) Ω V n)
    (f : Transform Ω n) (x : Ω) (B : Veil.Player (User (m z)) V n) :=
  ∀ w, Holds u z k G f x B w

def FixedRuns (u : Many.Test m q) (z k : Nat) (G : Data (User (m z)) Ω V n)
    (f : Transform Ω n) (x : Ω) (B : Veil.Player (User (m z)) V n) :=
  ∀ b, Holds u z k G f x B (fun _ ↦ b)

theorem Runs.player (good : Runs u z k G f x B) (p : Fin lo → Bits n) (le : lo ≤ hi) :
    FixedRuns (image u) z k G f x (Phase.player k hi p B) := by
  intro b ξ y i yes
  have sim := Phase.game_capture G f B k p b le (x,ξ)
  have sub := follows sim
  have old := And.intro (sim.score.mp yes.1) (sub.asked i.val yes.2)
  exact ⟨Public.visible _,⟨sub.dag,sub.edits,sub.asked⟩,old,good _ _ i old⟩

theorem Runs.stage (good : Runs u z k G f x B) (J : Phase.Partition Q N) (r : Phase.Seed n N Q) :
    FixedRuns (image u) z k G f x (Phase.stage J k r B) := by
  let y := Phase.ticket n N Q r
  exact good.player (Phase.truncate ((J.ord y.1).trans (J.le y.1)) y.2) (J.ord y.1)

theorem FixedRuns.trim {X I : Type} [DecidableEq I] (good : FixedRuns u z k G f x B)
    (F : Route.Plan (User (m z)) (Response (User (m z)) V n) X I) (j : I) :
    FixedRuns u z k G f x (F.trim j B) := by
  intro b ξ t i yes
  let H := (G.derived f).game
  rcases (F.policy j).stops H B k b (x,ξ) with same | ⟨_,_,_,eq⟩
  · have e : t = Public.visible (H.run B k (fun _ ↦ b) (x,ξ)) :=
      congrArg Public.visible (same false)
    rw [e] at yes ⊢
    exact good b ξ i yes
  have rejected : t.guess = false := congrArg Transcript.guess eq
  exact (Bool.false_ne_true (rejected.symm.trans yes.1.2)).elim

end

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
