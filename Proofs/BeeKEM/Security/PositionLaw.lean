module

public import Proofs.BeeKEM.Security.PositionProbe
public import Proofs.BeeKEM.Security.Observable

@[expose] public section

namespace Proofs.BeeKEM.Security.Position

open MeasureTheory IdealSecret SingleChallenge

variable {Ω K T : Type} (D : Ω → ReadTree K T) (P : T → Prop)

def stage (i : Nat) : Set (Coins Ω K) :=
  {ω | P ((D ω.1).eval (ReadTree.cut i ω.2))}

def hit (i : Nat) : Set (Coins Ω K) := {ω | (D ω.1).probe i ω.2 ≠ none}

def observe (b : Bool) (z : K) : Option (K × (K → T)) → Prop
  | none => False
  | some (real, run) => P (run (if b then real else z))

def event (i : Nat) (b : Bool) : Set (Coins Ω K) :=
  {ω | observe P b (ω.2 i) ((D ω.1).probe i ω.2)}

theorem event_past (i : Nat) (b : Bool) : Past (i+1) (event D P i b) := by
  intro x y eq
  simp only [event, Set.mem_ofPred_eq, eq.1, eq.2 i (Nat.lt_succ_self _),
    ReadTree.probe_prefix (i := i) (t := x.2) (v := y.2) _ (fun e he ↦ eq.2 e (by omega))]

theorem hit_past (i : Nat) : Past i (hit D i) := by
  intro x y eq
  simp only [hit, Set.mem_ofPred_eq, eq.1, ReadTree.probe_prefix _ eq.2]

theorem stage_past (i : Nat) : Past i (stage D P i) := by
  intro x y eq
  simp only [stage, Set.mem_ofPred_eq, eq.1, ReadTree.cut_prefix eq.2]

variable {D} (once : ∀ x, (D x).Once (fun _ ↦ True))
include once

theorem adjacent (i : Nat) :
    stage D P i ∩ hit D i = event D P i true ∧
    stage D P (i+1) ∩ hit D i = event D P i false ∧
    stage D P i \ hit D i = stage D P (i+1) \ hit D i := by
  refine ⟨?_, ?_, ?_⟩ <;> ext ω <;>
    have agree := (once ω.1).probe_spec i ω.2 <;>
    cases eq : (D ω.1).probe i ω.2 with
    | none =>
      rw [eq] at agree
      simp [stage, hit, event, observe, eq, show (D ω.1).eval (ReadTree.cut i ω.2) =
        (D ω.1).eval (ReadTree.cut (i+1) ω.2) from agree]
    | some p =>
      obtain ⟨v, f⟩ := p
      rw [eq] at agree
      obtain ⟨real, ideal⟩ := agree
      simp [stage, hit, event, observe, eq, real, ideal]

variable [MeasurableSpace Ω] [MeasurableSpace K] [Countable Ω] [Countable K]
    [MeasurableSingletonClass Ω] [MeasurableSingletonClass K]
    (ρ : Measure (Coins Ω K)) [IsFiniteMeasure ρ]

theorem step (i : Nat) :
    ρ.real (stage D P i) - ρ.real (stage D P (i+1)) =
      ρ.real (event D P i true) - ρ.real (event D P i false) := by
  have split (j : Nat) :
      ρ.real (stage D P j) =
      ρ.real (stage D P j ∩ hit D i) + ρ.real (stage D P j \ hit D i) :=
    (measureReal_inter_add_sdiff (hit_past D i).measurableSet).symm
  obtain ⟨real, ideal, idle⟩ := adjacent P once i
  rw [split i, split (i+1), real, ideal, idle, add_sub_add_right_eq_sub]

theorem sum (q : Nat) :
    ρ.real (stage D P 0) - ρ.real (stage D P q) =
      ∑ i ∈ Finset.range q, (ρ.real (event D P i true) - ρ.real (event D P i false)) := by
  rw [← Finset.sum_range_sub' (fun j ↦ ρ.real (stage D P j)) q]
  exact Finset.sum_congr rfl (fun i _ ↦ step P once ρ i)

end Proofs.BeeKEM.Security.Position
