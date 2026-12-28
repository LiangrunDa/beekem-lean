module

public import Proofs.BeeKEM.Security.CommonPrefixGuide

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Decision

def required (q : Nat) (s : Public.State (User m) P) : Request (User m) → Nat
  | .update u => s.1.elim 0 fun b ↦
    if ((b.tree u).key u).isSome then (Repeated.slot q b.rank).val+1 else 0
  | .compromise _ => s.1.elim 0 fun b ↦ min (q+1) (b.rank-1)
  | .reveal u c => (Public.read s u c).elim 0 fun p ↦ (Repeated.slot q p.op).val+1
  | _ => 0

variable (mark : User m → Bool) (hh : 0 < h) (fill : P.SK) (g : MapKey P n) (k : Nat)

def simulate (s : Public.State (User m) P) :
    Guide P n m X → Decision P m q h (Option X)
  | .done i => .done (some i)
  | .ask r next =>
    (collect mark (required q s r)).chain fun a ↦
      if a.permits hh fill k s r then
        let ans := a.send hh fill g k s r
        simulate ans.1 (next ans.2)
      else .done none

variable (K : Keys P) (e : P.SK ↪ Bits n) (f : Transform (Draw P m q h) n)
    (x : Draw P m q h) (t : Nat → Bits n) (w : Nat → Bool)

def Walks (N : Mask m q) (j : Nat) (s : Public.State (User m) P) : Guide P n m X → Prop
  | .done _ => True
  | .ask r next =>
    let d := required q s r
    let ans := actual (generate m q h hh K e) f x t w k j s r
    Fits mark d N ∧ (real mark d x).permits hh fill k s r = true ∧
      Walks N (j + r.cost) ans.1 (next ans.2)

theorem simulate_iff (matchKey : Matches g e f) (v : Wide.Valid K x)
    (N : Mask m q) (j : Nat) (s : Public.State (User m) P) (T : Guide P n m X) (i : X) :
    (simulate (q := q) mark hh fill g k s T).value (tape x) = some i ∧
        permitted N (simulate (q := q) mark hh fill g k s T) (tape x) ↔
      Guide.visit (generate m q h hh K e) f x t w k j s T = i ∧
      Walks mark hh fill k K e f x t w N j s T := by
  induction T generalizing j s with
  | done => simp [simulate, Guide.visit, Walks, permitted, value, eval]
  | ask r next ih =>
    rw [simulate, value_chain, permitted_chain, collect_value,
      collect_permitted, Guide.visit, Walks]
    dsimp only
    cases ok : (real mark (required q s r) x).permits hh fill k s r with
    | false => simp [value, eval]
    | true =>
      simp only [↓reduceIte, same_send mark hh fill matchKey v t w k j s r ok,
        true_and, and_left_comm (b := Fits _ _ _)]
      rw [ih _ (j+r.cost)]

variable (F : Opening P n m X)

def decideTree : Decision P m q h (Option X) :=
  (collect mark 0).chain fun a ↦
    simulate mark hh fill g k (none,∅) (F (fun u ↦ (a.start u).1))

def Works (N : Mask m q) : Prop :=
  N.initial = mark ∧ Walks mark hh fill k K e f x t w N 0 (none,∅) (F (registry x))

theorem decide_iff (matchKey : Matches g e f) (v : Wide.Valid K x) (N : Mask m q) (i : X) :
    (decideTree (q := q) mark hh fill g k F).value (tape x) = some i ∧
        permitted N (decideTree (q := q) mark hh fill g k F) (tape x) ↔
      selected F (generate m q h hh K e) f x t w k = i ∧ Works mark hh fill k K e f x t w F N := by
  rw [decideTree, value_chain, permitted_chain, collect_value, collect_permitted]
  have eq : Fits mark 0 N ↔ N.initial = mark := by simp [Fits]
  rw [eq, and_left_comm, simulate_iff mark hh fill g k K e f x t w matchKey v N 0]
  exact and_left_comm

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
