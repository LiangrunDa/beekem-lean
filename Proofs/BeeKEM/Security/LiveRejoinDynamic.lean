module

public import Proofs.BeeKEM.Security.LiveRejoinAllowed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin

open Live.Wave IdealSecret SingleChallenge
open Recovery.Choice (lead swap)

variable {U : Type} {P : Suite}

variable {Ω : Type} {n l d h : Nat} {a b : U} {xs : List U}

def capacity (m l d h : Nat) := 14 + 2*m + m*(m+1)/2 + 2*l + 3*d + 2*h

theorem capacity_poly {m l d h : Nat → Nat} (pm : PolyBound m) (pl : PolyBound l)
    (pd : PolyBound d) (ph : PolyBound h) :
    PolyBound (fun z ↦ capacity (m z) (l z) (d z) (h z)) := by
  have upper := (((((PolyBound.const 14).add ((PolyBound.const 2).mul pm)).add
    (pm.mul (pm.add (PolyBound.const 1)))).add ((PolyBound.const 2).mul pl)).add
    ((PolyBound.const 3).mul pd)).add ((PolyBound.const 2).mul ph)
  obtain ⟨c, z, hc⟩ := upper
  refine ⟨c, z, fun t ht ↦ le_trans ?_ (hc t ht)⟩
  dsimp only [capacity]
  have := Nat.div_le_self (m t*(m t+1)) 2
  omega

theorem cycles_length (a b : U) (e d : Nat) : (cycles a b e d).length = 3*d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [cycles, List.length_append, ih, cycle]; simp [Nat.mul_succ]

theorem length (a b : U) (xs : List U) (p l r : Nat) (watch : Watch) :
    (requests a b xs p l r watch).length ≤ capacity xs.length p l r + 1 := by
  have := setup_length a b xs p watch
  simp only [requests, phase, List.length_append, cycles_length, pair, request, exchange,
    sendTo, List.length_map, steps, List.length_replicate, close, List.length_cons,
    List.length_nil, capacity]
  omega

theorem bound (a b : U) (xs : List U) (p l r : Nat) (watch : Watch) (judge : Round.Judge U P n) :
    Game.QueryBound (player a b xs p l r watch judge) (capacity xs.length p l r + 1) :=
  (budget _ _).mono (length a b xs p l r watch)

structure Selection (U : Type) (P : Suite) (n l d h : Nat) extends Script U P n l h where
  loops : Fin (d+1)

abbrev Choose (U : Type) (P : Suite) (n l d h : Nat) := (U → P.PK) → Selection U P n l d h

def fixedRounds (d : Nat) (pick : Pick U P n l h) : Choose U P n l d h :=
  fun table ↦ ⟨pick table, Fin.last d⟩

def branch (a b : U) (xs : List U) (s : Selection U P n l d h) :=
  player (lead a b s.side) (lead b a s.side) xs s.p s.loops s.r s.watch s.judge

def dynamic (a b : U) (xs : List U) (pick : Choose U P n l d h) :
    Game.Player U (Archive.Response U P n)
  | .inl (.ready table) => branch a b xs (pick table) (.inl (.ready table))
  | _ => .stop false

theorem branch_bound (a b : U) (xs : List U) (s : Selection U P n l d h) :
    Game.QueryBound (branch a b xs s) (capacity xs.length l d h + 1) := by
  apply (bound (lead a b s.side) (lead b a s.side) xs s.p s.loops s.r s.watch s.judge).mono
  unfold capacity
  omega

theorem dynamic_bound (a b : U) (xs : List U) (pick : Choose U P n l d h) :
    Game.QueryBound (dynamic a b xs pick) (capacity xs.length l d h + 1) := by
  intro reply
  unfold dynamic
  split
  · exact branch_bound _ _ _ _ _
  · trivial

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (w : Nat → Bool) (ω : Coins Ω (Bits n)) (good : (a :: b :: xs).Nodup)
    (pick : Choose U P n l d h)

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
    Reached (lead a b s.side) (lead b a s.side) xs s.p s.loops s.r s.watch t.dag t.log := by
  intro s _
  exact derived D f k s.p s.loops s.r s.watch (swap good s.side) w ω s.judge

theorem dynamic_original :
    let s := pick (D.initial ω.1)
    let t := D.controller.source.game.run (dynamic a b xs pick) k w ω
    Reached (lead a b s.side) (lead b a s.side) xs s.p s.loops s.r s.watch t.dag t.log := by
  rw [← D.original]
  exact dynamic_derived D Data.unchanged k w ω good pick

theorem dynamic_scored (pos : 0 < k) (le : k ≤ (pick (D.initial ω.1)).r.val)
    (yes : (pick (D.initial ω.1)).judge = fun _ ↦ true) :
    let s := pick (D.initial ω.1)
    let t := (D.derived f).game.run (dynamic a b xs pick) k w ω
    let e := index s.p xs.length s.loops
    Screen.Accept k (e-1) t ∧ Screen.Accept k e t := by
  rw [actual]
  simp only [branch, yes]
  exact scored D f k _ _ _ _ (swap good _) w ω pos le

theorem dynamic_restored :
    let s := pick (D.initial ω.1)
    let y := D.derivedFinal f (dynamic a b xs pick) k w ω
    Restored (lead b a s.side) (D.initial ω.1 (lead b a s.side)) s.p xs.length s.loops y := by
  intro s _
  exact restored_derived D f k s.p s.loops s.r s.watch (swap good s.side) w ω s.judge

theorem dynamic_restored_original :
    let s := pick (D.initial ω.1)
    let y := D.controller.final (dynamic a b xs pick) k w ω
    Restored (lead b a s.side) (D.initial ω.1 (lead b a s.side)) s.p xs.length s.loops y := by
  intro s _
  exact restored_original D k s.p s.loops s.r s.watch (swap good s.side) w ω s.judge

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Rejoin
