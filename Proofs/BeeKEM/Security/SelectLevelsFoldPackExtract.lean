module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackGroup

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

theorem extract (add : Additive G) (nn : 0 ≤ δ) (size : U.card ≤ R)
    (tree : Fork (Storage.Branch.focus i) k R (Positive G sgn n k i δ) d p) :
    ∃ X : Label d → Pick m q n, Group U k i p X ∧
      ∀ l, δ < Storage.Branch.Cells.oriented sgn G ((X l).scored k) := by
  induction d generalizing p with
  | zero =>
    obtain ⟨B,C,sub,big⟩ := tree
    exact ⟨fun _ ↦ ⟨i,B,C⟩,⟨fun _ ↦ ⟨rfl,sub⟩,
      fun l r ne ↦ (ne (Subsingleton.elim l r)).elim⟩,fun _ ↦ big⟩
  | succ d ih =>
    obtain ⟨a,fan⟩ := tree
    obtain ⟨x,out,j,both⟩ := fan U size
    obtain ⟨_,_,eq,_⟩ := Storage.Branch.Cells.positive_live add nn
      (live_root Storage.Branch.Cells.positive_up (both true))
    change i = a at eq
    subst a
    choose Y group big using fun v ↦ ih (both v)
    let X : Label (d+1) → Pick m q n := fun l ↦ Y (l 0) (Fin.tail l)
    refine ⟨X,⟨fun l ↦ ⟨((group (l 0)).1 _).1,
      fun _ h ↦ (((group (l 0)).1 (Fin.tail l)).2 _ h).1⟩,?_⟩,fun l ↦ big _ _⟩
    intro l r ne
    by_cases same : l 0 = r 0
    · have diff : Fin.tail l ≠ Fin.tail r := by
        intro e
        apply ne
        ext u
        exact Fin.cases same (fun a ↦ congrFun e a) u
      unfold X
      rw [same]
      exact (group (r 0)).2 _ _ diff
    intro _ _
    refine ⟨x,out,j,l 0,fun _ h ↦ (((group (l 0)).1 (Fin.tail l)).2 _ h).2.2,?_⟩
    have eq : (!l 0) = r 0 := by
      revert same
      generalize l 0 = v
      generalize r 0 = w
      decide +revert
    rw [eq]
    exact fun _ h ↦ (((group (r 0)).1 (Fin.tail r)).2 _ h).2.2

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
