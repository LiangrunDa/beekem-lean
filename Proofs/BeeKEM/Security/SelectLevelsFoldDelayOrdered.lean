module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayFixed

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

variable {A : Strategy (User m) (Response (User m) P n)}
    {g : Veil.Cache (User m) P} {p : Rule (User m)} {l : Collect.Bag P}
    {x : User m} {e : Nat}

theorem idle_exact (ok : Exact p none A) (k : Nat) :
    Exact p none (idleSteps A k) := by
  induction k with
  | zero => exact ok
  | succ k ih =>
    rw [idleSteps,Exact]
    exact ⟨fun _ ↦ ⟨fun eq ↦ (nomatch eq),fun eq ↦ (nomatch eq)⟩,fun _ ↦ ih⟩

theorem exact_pad {z : Option (User m)} (ok : Exact p z A) (k : Nat) :
    Exact p z (pad k A) := by
  induction A generalizing k z with
  | stop => exact ok
  | ask r next ih =>
    rw [pad]
    split
    · rename_i yes
      obtain ⟨x,c,rfl⟩ := challenge yes
      cases z with
      | none => exact idle_exact ok k
      | some b =>
        rw [Exact] at ok
        cases (ok.1 b).mpr rfl
    rw [Exact] at ok ⊢
    exact ⟨ok.1,fun y ↦ ih y (ok.2 y) _⟩

theorem prefix_pad {xs : List (User m)} (ok : Prefix p xs A) (k : Nat) :
    Prefix p xs (pad k A) := by
  induction xs generalizing A k with
  | nil => exact exact_pad (show Exact p none A from ok) k
  | cons x xs ih =>
    cases A with
    | stop => contradiction
    | ask r next =>
      rw [Prefix] at ok
      obtain ⟨rfl,step⟩ := ok
      rw [pad,ite_eq_right (by simp [Request.cost] : (Request.compromise x).cost ≠ 1),Prefix]
      exact ⟨rfl,fun y ↦ ih (step y) _⟩

theorem ordered {B : Veil.Player (User m) P n} (ok : Ordered p B) (k : Nat) :
    Ordered p (player k B) := fun y ↦ prefix_pad (ok y) k

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Instant.Delay
