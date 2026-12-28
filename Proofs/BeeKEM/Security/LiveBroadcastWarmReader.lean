module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmCode

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}
open Cost (Tick)
open Common.Route.Adaptive (Inputs)
open Common.Route.Adaptive.Meter (Reader)
open Common.Route.Adaptive.Meter.Past
variable {u : Nat} (hh : 0 < h) (k : Nat)
    {w : Inputs P m q h} (R : Reader w)

def Code.route : Code P a → Nat → Tick (Window m)
  | .finish s, j => ⟨(s.stage j).window, 5⟩
  | .again next fee, j =>
    let report := recent hh R a (j+2) k
    let later := (next report.value).route (j+1)
    ⟨later.value, later.steps + (report.steps + fee report.value + 5)⟩

theorem Code.route_value (c : Code P a) (j : Nat) :
    (c.route hh k R j).value = (Rule.resolve (reports hh k a w) c.erase j).window := by
  induction c generalizing j with
  | finish => rfl
  | again next fee ih =>
    simp only [Code.route, recent_value, ih, Code.erase, Rule.resolve, reports]

def unit (q h u : Nat) := Common.Route.Adaptive.Meter.Past.price h q + u + 5

theorem Code.route_steps (cheap : R.Within) (c : Code P a) (j : Nat)
    (fits : c.erase.Fits q j) (speed : c.Within u) :
    (c.route hh k R j).steps ≤ (q+1-j) * unit q h u := by
  have enough := c.erase.budget fits
  induction c generalizing j with
  | finish =>
    have le : 5 ≤ unit q h u := Nat.le_add_left _ _
    exact le.trans (Nat.le_mul_of_pos_left _ (by omega))
  | again next fee ih =>
    let item := recent hh R a (j+2) k
    have step := speed item.value
    have tail := ih item.value (j+1) (fits item.value) step.2 ((next item.value).erase.budget (fits _))
    have price : item.steps ≤ Common.Route.Adaptive.Meter.Past.price h q :=
      recent_steps hh R a (j+2) k cheap (by omega)
    rw [show q+1-j = (q+1-(j+1))+1 by omega, Nat.succ_mul]
    exact Nat.add_le_add tail (Nat.add_le_add_right (Nat.add_le_add price step.1) 5)

namespace Program

variable (C : Program P m)

def run : Tick (Window m) :=
  let keys := registry R C.founder
  let first := recent hh R C.founder 1 k
  let next := C.start keys.value first.value
  let result := next.value.route hh k R 0
  ⟨result.value, keys.steps + (first.steps + next.steps + 5) + result.steps⟩

theorem run_value : (C.run hh k R).value = C.opening.route hh k w := by
  rw [run, Code.route_value, registry_value, recent_value]
  rfl

def cost (m q h u : Nat) := registryCost m h + unit q h u + (q+1) * unit q h u

theorem run_steps (cheap : R.Within) (ok : C.Valid q u) :
    (C.run hh k R).steps ≤ cost m q h u := by
  let keys := registry R C.founder
  let first := recent hh R C.founder 1 k
  have step := ok.speed keys.value first.value
  exact Nat.add_le_add (Nat.add_le_add (registry_steps R C.founder cheap)
    (Nat.add_le_add_right (Nat.add_le_add
      (recent_steps hh R C.founder 1 k cheap (Nat.succ_pos q)) step.1) 5))
    (Code.route_steps hh k R cheap _ 0 (ok.fits keys.value first.value) step.2)

theorem cost_poly {m q h u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pu : PolyBound u) :
    PolyBound (fun z ↦ cost (m z) (q z) (h z) (u z)) :=
  let per := ((Common.Route.Adaptive.Meter.Past.price_poly ph pq).add pu).add (PolyBound.const 5)
  ((registry_poly pm ph).add per).add ((pq.add (PolyBound.const 1)).mul per)

end Program
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
