module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayPad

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

theorem idle_fixed (ok : Target.Fixed i (j+k) w a) :
    Target.Fixed i j w (idleSteps a k) := by
  induction k generalizing j with
  | zero => exact ok
  | succ k ih =>
    rw [idleSteps,Target.Fixed]
    refine ⟨fun _ _ eq ↦ (nomatch eq),fun _ ↦ ?_⟩
    rw [skip,idle]
    exact ih (by rw [show j+1+k = j+(k+1) by omega]; exact ok)

theorem fixed (ok : Room i j w a) : Target.Fixed i j w (pad (i.2.2.2.val-j) a) := by
  induction a generalizing j w with
  | stop => trivial
  | ask r next ih =>
    rw [Room] at ok
    rw [pad]
    split
    · rename_i yes
      obtain ⟨x,c,eq⟩ := challenge yes
      obtain ⟨le,after⟩ := ok.2.1 x c eq
      apply idle_fixed
      rw [Nat.add_sub_of_le le,Target.Fixed]
      exact ⟨ok.1,fun y ↦ (after y).2.fixed i _ _⟩
    rename_i no
    rw [Target.Fixed]
    refine ⟨?_,fun y ↦ ?_⟩
    · rintro x c rfl
      exact (no rfl).elim
    rw [Nat.sub_sub]
    exact ih y (ok.2.2 y)

def player (k : Nat) (B : Game.Player (User m) R) : Game.Player (User m) R :=
  fun y ↦ pad k (B y)

theorem before {B : Game.Player (User m) R}
    (ok : ∀ y, Room i 0 (none,∅) (B y)) :
    Target.Before i (player i.2.2.2.val B) :=
  fun y ↦ fixed (ok y)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
