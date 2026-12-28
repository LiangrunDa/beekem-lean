module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPriorityAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
open Target (Choice ViewState Required advance)

variable {P : Suite} {n m q : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {i : Choice m q} {w : ViewState (User m)}
    {a b : Strategy (User m) R} {r s : Request (User m)}

def Quiet : Strategy U R → Prop
  | .stop _ => True
  | .ask req next => (∀ x c, req ≠ .challenge x c) ∧ ∀ y, Quiet (next y)

theorem fixed_quiet (old : Target.Fixed i j w a) (late : i.2.2.2.val < j) : Quiet a := by
  induction a generalizing j w with
  | stop => trivial
  | ask r next ih =>
    rw [Target.Fixed] at old
    refine ⟨fun x c eq ↦ late.ne (old.1 x c eq).2.2.2.2.symm,
      fun y ↦ ih y (old.2 y) (Nat.lt_succ_of_lt late)⟩

theorem Quiet.fixed (ok : Quiet a) (i : Choice m q) (j : Nat) (w : ViewState (User m)) :
    Target.Fixed i j w a := by
  induction a generalizing w j with
  | stop => trivial
  | ask r next ih =>
    rw [Quiet] at ok
    exact ⟨fun x c eq ↦ (ok.1 x c eq).elim,fun y ↦ ih y (ok.2 y) _ _⟩

def Room (i : Choice m q) : Nat → ViewState (User m) → Strategy (User m) R → Prop
  | _,_,.stop _ => True
  | j,w,.ask r next =>
    Required i i.2.2.2.val w r ∧
    (∀ x c, r = .challenge x c → j ≤ i.2.2.2.val ∧
      ∀ y, (next y).Within (q-i.2.2.2.val) ∧ Quiet (next y)) ∧
    ∀ y, Room i (j+1) (advance w r) (next y)

theorem idle (w : ViewState (User m)) (x : User m) :
    advance w (.create x [x]) = w := by
  rcases w with ⟨_|_,_⟩ <;> rfl

theorem read (w : ViewState (User m)) (x : User m) :
    advance w (.compromise x) = w := rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
