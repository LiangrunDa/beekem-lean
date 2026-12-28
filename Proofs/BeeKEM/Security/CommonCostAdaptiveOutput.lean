module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveFactory

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet

open MeasureTheory Batch.Path

variable {P : Suite} {m q h L n : Nat} {I σ : Type}

def atWindow (k : Nat) (s : Sheet m q L) := s.design k

namespace Factory

variable (F : Factory P m q h L I σ) (d : Nat) (input : I) (w : Inputs P m q h)

def final := F.output (F.result d input w).1

def permitted : Prop :=
  ∀ a ∈ (F.result d input w).2, ∀ r, a.allowed ((F.final d input w).menu.mask r) = true

theorem permitted_iff (k : Nat) :
    Decision.check (atWindow k) ((F.compile.tree d input).eval w) = true ↔
      F.permitted d input w := by
  rw [Decision.check_iff, tree_value]
  simp only [atWindow,Builder.emit_design,permitted,final,Menu.design]

theorem valid_iff (k : Nat) (t : Transcript (User m)) :
    (atWindow k ((F.compile.tree d input).eval w).1).ok t = true ↔
      ∃ r, ValidMask (F.final d input w).access k t ((F.final d input w).menu.mask r) := by
  rw [atWindow,design_value]
  exact Menu.chosen_iff _ _ _ _

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (start : Tags P q → I) (S : Sources P Unit) (A : Derived.Tagged P n m q)

def policy : Policy P m q h (Sheet m q L) := fun t ↦ F.compile.tree d (start t)

def Allowed : Prop :=
  ∀ᵐ x ∂draws S m q h, F.permitted d (start (Derived.tags x)) (Adaptive.tape x) →
    Public.Reads
      (fun a c ↦ (F.final d (start (Derived.tags x)) (Adaptive.tape x)).access a c = true)
      (A (Derived.tags x))

theorem supports (k : Nat) (ok : F.Allowed d start S A) :
    Supports (atWindow k) (F.policy d start) S A := by
  refine ok.mono fun x reads checked ↦ ?_
  let input := start (Derived.tags x)
  let w := Adaptive.tape x
  have permit := (F.permitted_iff d input w k).mp checked
  change ∃ use, Sound (atWindow k ((F.compile.tree d input).eval w).1) use ∧ _
  rw [atWindow,design_value]
  exact ⟨_,(F.final d input w).menu.sound k (F.final d input w).access, reads permit⟩

def Hit (x : Draw P m q h) (k : Nat) (t : Transcript (User m)) : Prop :=
  let input := start (Derived.tags x)
  let w := Adaptive.tape x
  let out := F.final d input w
  F.permitted d input w ∧ ∃ r, ValidMask out.access k t (out.menu.mask r)

theorem covers_iff (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (k : Nat) :
    Covers (atWindow k) (F.policy d start) S A D f ↔
      ∀ᵐ x ∂draws S m q h, ∀ y,
        let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
        Game.Accept k true t → F.Hit d start x k t := by
  simp only [Covers,trace,policy,Hit,permitted_iff,valid_iff]

end Factory

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet
