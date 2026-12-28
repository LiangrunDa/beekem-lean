module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmScript
public import Proofs.BeeKEM.Security.CommonCostAdaptiveRegistry

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}
open Common.Route.Adaptive (Inputs Agree Field Epoch Local)

variable (hh : 0 < h) (k : Nat) (a : User m)

def reports (w : Inputs P m q h) : Reports P :=
  fun j ↦ Common.Route.Adaptive.Meter.Past.pairs hh w a j k

theorem held_eq (K : Keys P) (e : P.SK ↪ Bits n) (x : Draw P m q h)
    (valid : Wide.Valid K x) {j : Nat} (pos : 0 < j) :
    let D := generate m q h hh K e
    held (D.publicInputs x) k a j = reports hh k a (Common.Route.Adaptive.tape x) j := by
  let D := generate m q h hh K e
  have pair (i : Address m q h) : (table x i, K.sk (table x i)) = x.1 i :=
    Prod.ext rfl (valid.1 i)
  refine (early_held D x a j k pos).2.trans ?_
  rw [earlyPairs, earlyKeys, latestKeys, List.map_take, List.map_append, List.map_ofFn,
    List.map_cons, List.map_nil, reports, Common.Route.Adaptive.Meter.Past.pairs]
  apply congrArg (List.take k)
  refine congrArg₂ List.append ?_ (congrArg (fun t ↦ [t]) (pair (Wide.init a)))
  apply congrArg List.ofFn
  funext i
  simp only [D, generate, Function.comp_apply, Wide.tape, dite_eq_left hh]
  exact pair _

variable {a} (plan : Policy P a)

def picked (w : Inputs P m q h) : Outcome a :=
  outcome plan (Common.Route.Adaptive.Meter.Past.initial w a) (reports hh k a w)

def choose (w : Inputs P m q h) : Window m := (picked hh k plan w).window

theorem picked_budget (fit : Fits q plan) (w : Inputs P m q h) :
    (picked hh k plan w).stage.budget ≤ q := covered _ _ _ fit

theorem picked_eq (K : Keys P) (e : P.SK ↪ Bits n) (x : Draw P m q h)
    (valid : Wide.Valid K x) :
    let D := generate m q h hh K e
    picked hh k plan (Common.Route.Adaptive.tape x) = selected (D.publicInputs x) k plan := by
  rw [picked, Common.Route.Adaptive.Meter.Past.initial_tape]
  exact replay _ _ _ _ (fun _ pos _ ↦ (held_eq hh k a K e x valid pos).symm)

theorem choose_eq (K : Keys P) (e : P.SK ↪ Bits n) (x : Draw P m q h)
    (valid : Wide.Valid K x) :
    let D := generate m q h hh K e
    choose hh k plan (Common.Route.Adaptive.tape x) = (selected (D.publicInputs x) k plan).window :=
  congrArg Outcome.window (picked_eq hh k plan K e x valid)

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
