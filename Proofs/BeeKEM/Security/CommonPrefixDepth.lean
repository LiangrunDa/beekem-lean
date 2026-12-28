module

public import Proofs.BeeKEM.Security.CommonPrefixCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

variable (mark : User m → Bool) (N : Mask m q)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)

def depth (j : Nat) (s : Public.State (User m) P) : Guide P n m X → Nat
  | .done _ => 0
  | .ask r next =>
    let ans := actual D f x t w k j s r
    max (required q s r) (depth (j+r.cost) ans.1 (next ans.2))

def Allowed (j : Nat) (s : Public.State (User m) P) : Guide P n m X → Prop
  | .done _ => True
  | .ask r next =>
    let ans := actual D f x t w k j s r
    RequestOK mark (D.publicInputs x) k s r ∧ Allowed (j+r.cost) ans.1 (next ans.2)

def depthOf (F : Opening P n m X) :=
  depth D f x t w k 0 (none,∅) (F (D.initial x))

def CanRead (F : Opening P n m X) :=
  Allowed mark D f x t w k 0 (none,∅) (F (D.initial x))

theorem before_max (a b : Nat) :
    (∀ i : Slot q, i.val < max a b → N.row i = false) ↔
      (∀ i : Slot q, i.val < a → N.row i = false) ∧
      (∀ i : Slot q, i.val < b → N.row i = false) := by
  simp only [lt_max_iff, or_imp, forall_and]

theorem along_iff (j : Nat) (s : Public.State (User m) P) (T : Guide P n m X) :
    Along mark N D f x t w k j s T ↔
      Allowed mark D f x t w k j s T ∧
        ∀ i : Slot q, i.val < depth D f x t w k j s T → N.row i = false := by
  induction T generalizing j s with
  | done => simp [Along, Allowed, depth]
  | ask r next ih =>
    simp only [Along, Allowed, depth, before_max, ih]
    exact ⟨fun a ↦ ⟨⟨a.1,a.2.2.1⟩,a.2.1,a.2.2.2⟩,
      fun a ↦ ⟨a.1.1,a.2.1,a.1.2,a.2.2⟩⟩

theorem ready_iff (F : Opening P n m X) :
    Ready mark N D f x t w k F ↔
      CanRead mark D f x t w k F ∧ Fits mark (depthOf D f x t w k F) N := by
  rw [Ready, along_iff, and_left_comm]
  rfl

variable (hh : 0 < h) (fill : P.SK) (K : Keys P) (e : P.SK ↪ Bits n)

local notation "G" => generate m q h hh K e

theorem used (j : Nat) (s : Public.State (User m) P) (T : Guide P n m X)
    (path : Walks mark hh fill k K e f x t w N j s T) :
    ∀ i : Slot q, i.val < depth G f x t w k j s T → N.row i = false := by
  induction T generalizing j s with
  | done => simp [depth]
  | ask r next ih =>
    obtain ⟨early,_,tail⟩ := path
    simp only [depth, before_max]
    exact ⟨early.2, ih _ _ _ tail⟩

theorem works_iff (F : Opening P n m X) (ok : CanRead mark G f x t w k F) :
    Works mark hh fill k K e f x t w F N ↔ Fits mark (depthOf G f x t w k F) N :=
  ⟨fun pass ↦ ⟨pass.1,used mark N f x t w k hh fill K e _ _ _ pass.2⟩,
    fun fits ↦ works mark N f x t w k hh fill K e F
      ((ready_iff mark N G f x t w k F).mpr ⟨ok,fits⟩)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
