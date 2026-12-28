module

public import Proofs.BeeKEM.Security.SelectLevelsFoldLeafUniform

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

theorem live_root {m q : Nat} {g : Storage.Branch.Request m q} {p : Storage.Branch.Event m}
    {live : Storage.Branch.Event m → Prop}
    (up : Storage.Branch.Cells.Upward live) (tree : Fork g k R live d p) : live p := by
  induction d generalizing p with
  | zero => exact tree
  | succ d ih =>
    obtain ⟨i,fan⟩ := tree
    obtain ⟨x,_,j,deep⟩ := fan ∅ (by simp)
    exact up (fun _ h ↦ h.1) (ih (deep true))

def Absent (F : Score m) (D : Library m q) (u : Test m q) (R d : Nat) :=
  ∀ a : Nat, ∃ l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    Clear F D u R d (threshold a) z k

theorem Tiny.absent (small : Tiny F q (width D R d)) : Absent F D u R d := by
  intro a
  obtain ⟨l,low⟩ := small.uniform a
  refine ⟨l,?_⟩
  intro z hz k pos cap i v tree
  unfold Tall at tree
  obtain ⟨B,C,_,big⟩ := live_root Storage.Branch.Cells.positive_up tree
  have bound := low z hz k pos cap ⟨i,B,C⟩
  cases v
  · exact big.not_ge ((neg_le_abs _).trans bound)
  · exact big.not_ge ((le_abs_self _).trans bound)

theorem Absent.not_rich (no : Absent F D u R d) (C : Covers D u) : ¬ Rich F q := by
  intro rich
  obtain ⟨a,h⟩ := rich d
  obtain ⟨l,none⟩ := no a
  obtain ⟨z,hz,k,pos,cap,i,v,tall⟩ := h R D u C l
  exact none z hz k pos cap i v tall

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
