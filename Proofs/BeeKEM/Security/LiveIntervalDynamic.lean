module

public import Proofs.BeeKEM.Security.LiveIntervalAllowed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery

open Live.Wave IdealSecret SingleChallenge
open Recovery.Choice (lead swap)

variable {U : Type} {P : Suite}

variable {Ω : Type} {n l h : Nat} {a b : U} {xs : List U}

def capacity (m l h : Nat) := cost m h + 1 + 2*l

theorem capacity_poly {m l h : Nat → Nat} (pm : PolyBound m) (pl : PolyBound l)
    (ph : PolyBound h) : PolyBound (fun z ↦ capacity (m z) (l z) (h z)) :=
  ((cost_poly pm ph).add (PolyBound.const 1)).add ((PolyBound.const 2).mul pl)

theorem warm_length (a : U) (watch : Watch) (l : Nat) :
    (warm a watch l).length ≤ 1+2*l := by
  induction l with
  | zero => simp [warm]
  | succ l ih => rw [warm]; split <;> simp only [List.length_append,
      List.length_cons, List.length_nil] <;> omega

theorem setup_length (a b : U) (xs : List U) (p : Nat) (watch : Watch) :
    (setup a b p watch xs).length ≤ 6 + 2*xs.length + xs.length*(xs.length+1)/2 + 1 + 2*p := by
  induction xs with
  | nil =>
    have := warm_length a (observe p watch) (p+1)
    simp only [setup, base, sent, added, sendTo, List.length_map, List.length_append,
      List.length_cons, List.length_nil]
    omega
  | cons x xs ih =>
    rw [setup, List.length_append, added, List.length_cons, sendTo, List.length_map,
      List.length_cons, List.length_cons, List.length_cons, show (xs.length + 1) * (xs.length + 1 + 1) =
        xs.length * (xs.length + 1) + 2 * (xs.length + 1) by ring]
    omega

theorem length (a b : U) (xs : List U) (p r : Nat) (watch : Watch) :
    (requests a b xs p r watch).length ≤ capacity xs.length p r + 1 := by
  have := setup_length a b xs p watch
  simp only [requests, phase, List.length_append, pair, request, exchange, sendTo, List.length_map,
    steps, List.length_replicate, close, List.length_cons, List.length_nil, capacity, cost]
  omega

theorem bound (a b : U) (xs : List U) (p r : Nat) (watch : Watch) (judge : Round.Judge U P n) :
    Game.QueryBound (player a b xs p r watch judge) (capacity xs.length p r + 1) :=
  (budget _ _).mono (length a b xs p r watch)

structure Script (U : Type) (P : Suite) (n l h : Nat) where
  side : Fin 2
  p : Fin (l+1)
  r : Fin (h+1)
  watch : Watch
  judge : Round.Judge U P n

abbrev Pick (U : Type) (P : Suite) (n l h : Nat) := (U → P.PK) → Script U P n l h

def fixed {p r : Nat} (watch : Watch) (judge : Round.Judge U P n) : Pick U P n p r :=
  fun _ ↦ ⟨0, Fin.last p, Fin.last r, watch, judge⟩

def branch (a b : U) (xs : List U) (s : Script U P n l h) :=
  player (lead a b s.side) (lead b a s.side) xs s.p s.r s.watch s.judge

def dynamic (a b : U) (xs : List U) (pick : Pick U P n l h) :
    Game.Player U (Archive.Response U P n)
  | .inl (.ready table) => branch a b xs (pick table) (.inl (.ready table))
  | _ => .stop false

theorem branch_bound (a b : U) (xs : List U) (s : Script U P n l h) :
    Game.QueryBound (branch a b xs s) (capacity xs.length l h + 1) := by
  apply (bound (lead a b s.side) (lead b a s.side) xs s.p s.r s.watch s.judge).mono
  unfold capacity cost
  omega

theorem dynamic_bound (a b : U) (xs : List U) (pick : Pick U P n l h) :
    Game.QueryBound (dynamic a b xs pick) (capacity xs.length l h + 1) := by
  intro reply
  unfold dynamic
  split
  · exact branch_bound _ _ _ _ _
  · trivial

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) (good : (a :: b :: xs).Nodup)
    (pick : Pick U P n l h)

theorem actual (a b : U) (xs : List U) :
    (D.derived f).game.run (dynamic a b xs pick) k w ω =
      (D.derived f).game.run (branch a b xs (pick (D.initial ω.1))) k w ω := rfl

theorem actual_final (a b : U) (xs : List U) :
    D.derivedFinal f (dynamic a b xs pick) k w ω =
      D.derivedFinal f (branch a b xs (pick (D.initial ω.1))) k w ω := rfl

include good

theorem dynamic_derived :
    let s := pick (D.initial ω.1)
    let t := (D.derived f).game.run (dynamic a b xs pick) k w ω
    Reached (lead a b s.side) (lead b a s.side) xs s.p s.r s.watch t.dag t.log := by
  intro s _
  exact derived D f k s.p s.r s.watch (swap good s.side) w ω s.judge

theorem dynamic_original :
    let s := pick (D.initial ω.1)
    let t := D.controller.source.game.run (dynamic a b xs pick) k w ω
    Reached (lead a b s.side) (lead b a s.side) xs s.p s.r s.watch t.dag t.log := by
  rw [← D.original]
  exact dynamic_derived D Data.unchanged k w ω good pick

theorem dynamic_scored (pos : 0 < k) (le : k ≤ (pick (D.initial ω.1)).r.val)
    (yes : (pick (D.initial ω.1)).judge = fun _ ↦ true) :
    let s := pick (D.initial ω.1)
    let t := (D.derived f).game.run (dynamic a b xs pick) k w ω
    let e := target s.p xs.length
    Screen.Accept k (e-1) t ∧ Screen.Accept k e t := by
  rw [actual]
  simp only [branch, yes]
  exact scored D f k _ _ _ (swap good _) w ω pos le

omit good

open Wide Wide.Select

theorem dynamic_allows {m q : Nat} (D : Data (User m) Ω P n)
    (f : Transform Ω n) {a b : User m} {xs : List (User m)} (good : (a :: b :: xs).Nodup)
    (pick : Pick (User m) P n l h) (i : Wide.Slot q) :
    let t := (D.derived f).game.run (dynamic a b xs pick) k w ω
    Screen.Accept k i.val (Public.visible t) →
      (Interval.Offsets.pair a b (xs.length+1)).Allows i t := by
  intro t score
  have ok := dynamic_derived D f k w ω good pick
  have which := ok.marked (t := t) rfl score
  apply ok.allows which
  unfold lead
  split <;> simp

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery
