module

public import Proofs.BeeKEM.Security.PhasePrivateIdealPanel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}

variable {X : Nat → Type}

def menu (q : Nat → Nat) (A : Nat → DrawCode r X) :
    DrawCode r (fun z ↦ Nat → X z) :=
  fun z i ↦
    let read := fun a ↦ A a z i
    ⟨fun k ↦ (read (cap (q z+1) k)).value,
      (∑ j : Fin (q z+3), ((read j.val).steps+3)) + 7⟩

def SetupCost (A : Nat → DrawCode r X) :=
  ∃ p, PolyBound p ∧ ∀ a z i, (A a z i).steps ≤ p z

theorem menu_fast {A : Nat → DrawCode r X} (pq : PolyBound q) (ready : SetupCost A) :
    Fast (menu q A) := by
  obtain ⟨p,pp,ok⟩ := ready
  refine ⟨_,((pq.add (PolyBound.const 3)).mul (pp.add (PolyBound.const 3))).add
    (PolyBound.const 7),fun z i ↦ Nat.add_le_add_right ?_ _⟩
  exact (Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ Nat.add_le_add_right
    (ok (Fin.val (n := q z+3) j) z i) 3)).trans (by simp)

def RawReady (q : Nat → Nat) (A : Nat → Original P bits m σ r) :=
  SetupCost A ∧ ∃ u, PolyBound u ∧ ∀ a z i, (A a z i).value.Within (q z+1) (u z)

def FlexReady (T : Nat → Tagged P bits m q σ r) :=
  SetupCost T ∧ ∃ u, PolyBound u ∧ ∀ a z i, Actor.Fits (T a z i).value (u z)

theorem RawReady.fixed {A : Nat → Original P bits m σ r} (active : RawReady q A) :
    ∃ u, PolyBound u ∧ ∀ a j, Actor.RawPrice q u (fix (A a) j) := by
  obtain ⟨u,pu,fee⟩ := active.2
  exact ⟨u,pu,fun a _ z ↦ fee a z _⟩

theorem FlexReady.fixed {T : Nat → Tagged P bits m q σ r} (active : FlexReady T) :
    ∃ u, PolyBound u ∧ ∀ a j, Actor.FlexPrice u (fix (T a) j) := by
  obtain ⟨u,pu,fee⟩ := active.2
  exact ⟨u,pu,fun a _ z ↦ fee a z _⟩

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
