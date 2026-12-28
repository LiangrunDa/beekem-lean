module

public import Proofs.BeeKEM.Security.LiveAllowedTargets

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.AllowedTargets

open MeasureTheory IdealSecret Batch.Path Finset

structure Table (q B L : Nat) where
  index : Fin B ↪ Wide.Slot q
  fits : L ≤ q+1
  early : ∀ i, (index i).val < L

namespace Table

variable {P : Suite} {Ω U : Type} {q B L n : Nat} (J : Table q B L)

def trim {α : Type} (D : Wide.Slot q → Wide.Slot q → α) : Fin B → Fin L → α :=
  fun i j ↦ D (J.index i) (Fin.castLE J.fits j)

def cells {α : Type} (D : Wide.Slot q → Wide.Slot q → α) : Fin (B*L) → α :=
  combine (J.trim D)

theorem sum (p : Wide.Slot q → ℝ)
    (vanish : ∀ i, (∀ j, J.index j ≠ i) → p i = 0) :
    ∑ i, p i = ∑ j, p (J.index j) := by
  rw [← sum_image J.index.injective.injOn]
  refine (sum_subset (subset_univ _) fun i _ out ↦ vanish i ?_).symm
  intro j eq
  exact out (eq ▸ mem_image_of_mem _ (mem_univ j))

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (A : Ω → Game.Player U (Archive.Response U P n)) (k : Nat)

def Covers (A : Game.Player U (Archive.Response U P n)) (k : Nat) : Prop :=
  ∀ (I : Public.Inputs U P) (out : Public.Root U P → Bits n) (p : ReadTree.Policy (Bits n))
    (u : U) (c : Nat) (i : Wide.Slot q),
    Query.challenge u c (i.val+1) ∈ (((I.tree A k).fill out).eval p).log →
    ∃ j, J.index j = i

def Scores : Prop :=
  ∀ (x : Ω) (t : Nat → Bits n) (i : Wide.Slot q) (b : Bool),
    Screen.Accept k i.val ((D.derivedView f A k x).eval
      (ReadTree.cut (if b then i.val else i.val+1) t)) → ∃ j, J.index j = i

theorem scores (covered : ∀ x, J.Covers (A x) k) : J.Scores D f A k := by
  intro x t i b hit
  obtain ⟨u, c, hc⟩ := hit.2.1
  exact covered x (D.publicInputs x) (fun p ↦ f x p.op (D.rootOutput x p))
    (ReadTree.cut (if b then i.val else i.val+1) t) u c i hc

variable [MeasurableSpace Ω] (μ : Measure Ω)

theorem reduce (p : Wide.Slot q → Bool → ℝ)
    (exactly : ∀ i b, Screen.slice D f A k μ i.val b = p i b) (ok : J.Scores D f A k) :
    ∑ i, diff (p i) = ∑ j, diff (p (J.index j)) := by
  refine J.sum _ fun i out ↦ ?_
  have empty (b : Bool) :
      Position.stage (D.derivedView f A k) (Screen.Accept k i.val)
        (if b then i.val else i.val+1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro ω hit
    obtain ⟨j, eq⟩ := ok ω.1 ω.2 i b hit
    exact out j eq
  rw [diff, ← exactly, ← exactly, Screen.slice, Screen.slice, empty true, empty false, sub_self]

end Table

end Proofs.BeeKEM.Security.Live.AllowedTargets
