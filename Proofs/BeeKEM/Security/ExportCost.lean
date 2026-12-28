module

public import Proofs.BeeKEM.Security.ExportFamily
public import Proofs.BeeKEM.Security.LinearPoolEfficient

@[expose] public section

namespace Proofs.BeeKEM.Security.Export.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open IdealSecret MeasureTheory
open Cost (Tick)
open Linear.Machine (FinalCode FinalLimited)
open Wave.Machine (limit)

abbrev Code (P : Suite) (W : Type) (h N : Nat) :=
  Nat → Pool.Sim P W h N → Public P 1 → P.DK → Tick Bool

variable {P : Suite} {W : Type} {n h N Q p : Nat} {F : Linear.Roots P W n h N Q}
    (U : FinalCode F) (enc : P.DK → Bits n)

def hk : Code P W h N := fun j s pub key ↦
  if hj : j < Q then
    let x := Cost.Pool.output (U ⟨j, hj⟩) ((pub.peer 0, pub.focus, enc key), s)
    ⟨x.value, x.steps + 12⟩
  else ⟨false, 6⟩

abbrev Raw (P : Suite) (W : Type) (h N : Nat) := Nat × Batch.Tape P (Pool.Sim P W h N) 1

def trial (B : Code P W h N) (b : Bool) (x : Raw P W h N) : Tick Bool :=
  B x.1 x.2.1 (view x.2) (Batch.derived x.2 b 0)

theorem hk_value (b : Bool) (x : Raw P W h N) :
    (trial (hk U enc) b x).value = runOut F enc b x := by
  simp only [trial, hk, runOut, Wave.select]
  split
  · exact Cost.Pool.output_value _ _
  · rfl

variable {U}

theorem hk_steps (budget : FinalLimited U p) (j : Nat) (s : Pool.Sim P W h N)
    (pub : Public P 1) (key : P.DK) : (hk U enc j s pub key).steps ≤ limit h N p := by
  rw [hk, limit]
  split
  · rename_i hj
    exact Nat.add_le_add (Cost.Pool.output_steps _ (budget ⟨j, hj⟩) _) (by decide)
  · change 6 ≤ _
    omega

def KeyTime (B : Code P W h N) (unit bound : Nat) : Prop :=
  ∀ j s pub key, (B j s pub key).steps * unit ≤ bound

theorem time (budget : FinalLimited U p) (unit : Nat) :
    KeyTime (hk U enc) unit (limit h N p * unit) :=
  fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (hk_steps enc budget _ _ _ _)

variable (U) [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def game (Q : Nat) (B : Code P W h N) (b : Bool) : ℝ :=
  ((Position.draw Q).prod (tapes S h N 1)).real {x | (trial B b x).value = true}

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem hk_law : game S Q (hk U enc) = testOut F S enc := by
  funext b
  simp only [game, hk_value, testOut_law]

theorem hk_prob :
    game S Q (hk U enc) = (observer F enc).prob (hkr (tapes S h N)) := by
  rw [hk_law]
  exact (funext (observer_prob F enc S)).symm

end Proofs.BeeKEM.Security.Export.Machine
