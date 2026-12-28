module

public import Proofs.BeeKEM.Security.CommonRouteWeight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

abbrev Initial (P : Suite) (m : Nat) := User m → P.PK
abbrev Tags (P : Suite) (q : Nat) := Slot q → P.PK

def registry (x : Draw P m q h) : Initial P m := fun u ↦ table x (init u)

def load (mark : User m → Bool) (pool : Index m q h → P.PK)
    (side : Draw P m q h) : Initial P m :=
  fun u ↦ if mark u then pool (code m q h (init u)) else registry side u

theorem load_eq (K : Keys P) (j : Slot q) (w : Sample P n m q h) (M : Mask m q) :
    load M.initial w.2 w.1.1.2.1.1 = registry (world M K j w) := by
  funext u
  unfold load registry
  cases eq : M.initial u with
  | true => exact (name_old M K j w (a := init u) trivial eq).symm
  | false =>
    have keep : (world M K j w).1 (init u) = w.1.1.2.1.1.1 (init u) :=
      assign_keep M j _ (a := init u) eq
    exact congrArg Prod.fst keep.symm

variable (F : X → Component m q) (K : Keys P)

section InitialChoice

variable (mark : User m → Bool) (sel : Initial P m → X)

def initial : Branch P m q h X := fun x ↦ sel (registry x)

def fromInitial : RawPick P m q h X := fun _ pool x ↦ sel (load mark pool x)

def fromInitialFlex : FlexPick P m q h X := fun _ pool x _ ↦ sel (load mark pool x)

theorem initial_stable : Stable (h := h) (initial sel) F := fun _ _ ↦ Iff.rfl

theorem initial_match (same : ∀ i, (F i).mask.initial = mark) :
    RawMatch (h := h) (initial sel) F K (fromInitial mark sel) := by
  intro i j _ n w
  rw [fromInitial, ← same i, load_eq K j, initial]

theorem initial_flex (same : ∀ i, (F i).mask.initial = mark) :
    FlexMatch (h := h) (initial sel) F K (fromInitialFlex mark sel) :=
  fun i j active _ w ↦ initial_match F K mark sel same i j active w

end InitialChoice

section Header

variable (mark : Tags P q → User m → Bool) (sel : Tags P q → Initial P m → X)

def header : Branch P m q h X := fun x ↦ sel (Derived.tags x) (registry x)

def fromHeader : FlexPick P m q h X :=
  fun j pool x aux ↦
    let tags := Function.update (Derived.tags x) j aux
    sel tags (load (mark tags) pool x)

theorem header_stable : Stable (h := h) (header sel) F := fun _ _ ↦ Iff.rfl

theorem header_match (same : ∀ t keys, (F (sel t keys)).mask.initial = mark t) :
    FlexMatch (h := h) (header sel) F K (fromHeader mark sel) := by
  intro i j _ n w
  let t := Derived.tags (world (F i).mask K j w)
  have eq (keys) (select : sel t keys = i) :
      load (mark t) w.2 w.1.1.2.1.1 = registry (world (F i).mask K j w) := by
    rw [← same t keys, select, load_eq K j]
  simp only [fromHeader, header, tags_eq (F i).mask K j w]
  exact ⟨fun take ↦ (congrArg (sel t) (eq _ take)).symm.trans take,
    fun take ↦ (congrArg (sel t) (eq _ take)).trans take⟩

end Header

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route
