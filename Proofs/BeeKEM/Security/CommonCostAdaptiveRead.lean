module

public import Proofs.BeeKEM.Security.CommonAdaptiveInputs
public import Proofs.BeeKEM.Security.CommonCostRouteFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter

open Cost (Tick)
open Select.Meter.Log (fillBound fill_poly)

variable {P : Suite} {m q h : Nat}

structure Reader (w : Inputs P m q h) where
  get : ∀ a : Field m q, Tick (a.Answer P h)
  correct : ∀ a, (get a).value = w a

def readCost (h : Nat) := fillBound h 12 + 12

def Reader.Within {w : Inputs P m q h} (R : Reader w) :=
  ∀ a, (R.get a).steps ≤ readCost h

theorem read_poly {h : Nat → Nat} (ph : PolyBound h) :
    PolyBound (fun z ↦ readCost (h z)) :=
  (fill_poly ph (PolyBound.const 12)).add (PolyBound.const 12)

section Read

variable (pool : Index m q h → P.PK) (x : Draw P m q h)

def fetch : (a : Field m q) → Tick (a.Answer P h)
  | .registered u => ⟨pool (code m q h (init u)),10⟩
  | .localKey u => ⟨x.1 (init u),4⟩
  | .dummy j =>
    let line := Cost.Path.table (fun l ↦ (⟨pool (code m q h (spare j l)),12⟩ : Tick P.PK))
    ⟨line.value,line.steps+4⟩
  | .epoch j =>
    let line := Cost.Path.table (fun l ↦ (⟨x.1 (focus j l),6⟩ : Tick (Batch.Pair P)))
    ⟨(line.value,x.2 j),line.steps+6⟩

theorem fetch_value (a : Field m q) : (fetch pool x a).value = experiment pool x a := by
  cases a <;> simp only [fetch,experiment,readEpoch,Cost.Path.table_value] <;> rfl

theorem fetch_steps (a : Field m q) : (fetch pool x a).steps ≤ readCost h := by
  cases a with
  | registered => exact Nat.le_trans (by decide : 10 ≤ 12) (Nat.le_add_left 12 _)
  | localKey => exact Nat.le_trans (by decide : 4 ≤ 12) (Nat.le_add_left 12 _)
  | dummy =>
    exact Nat.add_le_add (Cost.Path.table_steps (fun _ ↦ le_rfl)) (by decide : 4 ≤ 12)
  | epoch =>
    exact Nat.add_le_add (Cost.Path.table_steps (fun _ ↦ (by decide : 6 ≤ 12)))
      (by decide : 6 ≤ 12)

def simulated : Reader (experiment pool x) := ⟨fetch pool x,fetch_value pool x⟩

theorem simulated_within : (simulated pool x).Within := fetch_steps pool x

def original : Reader (Adaptive.tape x) where
  get := fetch (Wide.table x ∘ (code m q h).symm) x
  correct a := by
    rw [fetch_value]
    cases a <;> simp only [experiment, Adaptive.tape, Function.comp_apply, Equiv.symm_apply_apply] <;> rfl

theorem original_within : (original x).Within := fetch_steps _ x

end Read

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter
