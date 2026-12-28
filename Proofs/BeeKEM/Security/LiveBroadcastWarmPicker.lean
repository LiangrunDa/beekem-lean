module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmReader

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}

open Cost (Tick)
open Common.Route (Tags)
open Common.Route.Meter (Picker rawPicker ignoreTag)
open Common.Route.Adaptive.Meter (simulated simulated_within)

abbrev Config (P : Suite) (m q : Nat) := Tags P q → Tick (Program P m)

variable {u : Nat} (hh : 0 < h) (k : Nat)

namespace Program

variable (C : Program P m)

def picker (q : Nat) :
    Picker (ignoreTag (q := q) (Common.Route.Adaptive.choose (C.opening.route hh k))) :=
  rawPicker (fun _ pool x ↦ C.run hh k (simulated pool x))
    (fun _ pool x ↦ C.run_value hh k (simulated pool x))

theorem picker_steps (ok : C.Valid q u) :
    (C.picker hh k q).Within (cost m q h u) :=
  fun _ pool x _ ↦ C.run_steps hh k _ (simulated_within pool x) ok

end Program

namespace Config

variable (C : Config P m q)

def Valid (u : Nat) := ∀ t, (C t).steps ≤ u ∧ (C t).value.Valid q u

def route (t : Tags P q) : Common.Route.Adaptive.Inputs P m q h → Window m :=
  (C t).value.opening.route hh k

def picker : Picker (Common.Route.Adaptive.dispatch (route hh k C)) where
  run j pool x y :=
    let ids := Derived.Meter.register j x y
    let next := C ids.value
    let result := next.value.run hh k (simulated pool x)
    ⟨result.value, ids.steps + next.steps + result.steps + 5⟩
  correct _ _ _ _ := by
    simp only [Program.run_value, Derived.Meter.register_value, Common.Route.Adaptive.dispatch, route]

def cost (m q h u : Nat) := (q+1)*6 + 2 + u + Program.cost m q h u + 5

theorem picker_steps (ok : Valid C u) :
    (picker hh k C).Within (cost m q h u) := by
  intro j pool x y
  have cfg := ok (Derived.Meter.register j x y).value
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Derived.Meter.register_steps j x y) cfg.1)
    (Program.run_steps hh k _ _ (simulated_within pool x) cfg.2)) 5

theorem cost_poly {m q h u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (m z) (q z) (h z) (u z)) :=
  let reg := ((pq.add (PolyBound.const 1)).mul (PolyBound.const 6)).add (PolyBound.const 2)
  ((reg.add pu).add (Program.cost_poly pm pq ph pu)).add (PolyBound.const 5)

end Config
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
