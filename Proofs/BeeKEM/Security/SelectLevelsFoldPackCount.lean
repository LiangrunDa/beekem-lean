module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackExtract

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

namespace Leaf

variable {N : Nat → Nat}

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

variable {m q n : Nat} {i : Slot q} {p r : Storage.Branch.Event m}
    {U : Finset (User m)} {G : Storage.Branch.Event m → ℝ} {δ : ℝ}
    {X : (Fin d → Bool) → Pick m q n}

theorem Group.at_most_one (h : Group U k i p X)
    (B : Storage.Table m q) (l l' : Label d)
    {t t' : Transcript (User m)} (left : (X l).scored k t) (right : (X l').scored k t')
    (a : Storage.Matches B k i t) (b : Storage.Matches B k i t') : l = l' := by
  by_contra ne
  exact (h.2 _ _ ne).conflict B left right a b

theorem Group.unique (h : Group U k i p X) :
    Storage.Branch.Cells.Unique (fun l ↦ (X l).scored k) := by
  intro t l l' left right
  have hit := left.1.2.1.1
  rw [(h.1 l).1] at hit
  have ok := Storage.select_matches left.1.1 hit
  exact h.at_most_one _ _ _ left right ok ok

theorem Group.sum (h : Group U k i p X) (add : Additive G) (v : Bool) :
    Storage.Branch.Cells.oriented v G (fun t ↦ ∃ l, (X l).scored k t) =
      ∑ l, Storage.Branch.Cells.oriented v G ((X l).scored k) :=
  Storage.Branch.Cells.partition (Storage.Branch.Cells.oriented_add add v) h.unique

theorem Group.lower (h : Group U k i p X) {N : Nat} (B : Fin N → Storage.Table m q)
    (all : ∀ l, ∃ t, (X l).scored k t ∧ ∃ j, Storage.Matches (B j) k i t) :
    2^d ≤ N := by
  choose t hit j good using all
  have inj : Function.Injective j := by
    intro l r e
    exact h.at_most_one (B (j r)) _ _ (hit l) (hit r) (e ▸ good l) (good r)
  simpa only [count,Fintype.card_fin] using Fintype.card_le_of_injective j inj

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
