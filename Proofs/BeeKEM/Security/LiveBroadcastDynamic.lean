module

public import Proofs.BeeKEM.Security.LiveBroadcastPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast

open Live.Wave IdealSecret SingleChallenge
open Recovery.Choice (lead swap)

variable {U : Type} {P : Suite}

variable {Ω : Type} {n l h : Nat} {a b : U} {xs : List U}

def capacity (m l h : Nat) :=
  6 + 2*m + m*(m+1)/2 + 2*l + (m+2)*2 + (m+2)*(m+1) + (m+2)*h + (m+2)

theorem capacity_poly {m l h : Nat → Nat} (pm : PolyBound m) (pl : PolyBound l)
    (ph : PolyBound h) : PolyBound (fun z ↦ capacity (m z) (l z) (h z)) := by
  have users := pm.add (PolyBound.const 2)
  have upper := ((((PolyBound.const 6).add ((PolyBound.const 2).mul pm)).add
    (pm.mul (pm.add (PolyBound.const 1)))).add ((PolyBound.const 2).mul pl))
  have wide := (((upper.add (users.mul (PolyBound.const 2))).add
    (users.mul (pm.add (PolyBound.const 1)))).add (users.mul ph)).add users
  obtain ⟨c, z, hc⟩ := wide
  refine ⟨c, z, fun t ht ↦ le_trans ?_ (hc t ht)⟩
  dsimp only [capacity]
  have := Nat.div_le_self (m t*(m t+1)) 2
  omega

theorem send_length (c : U → Nat) (us : List U) : (send c us).length = us.length*2 := by
  induction us with
  | nil => rfl
  | cons u us ih =>
    simp only [send, List.flatMap_cons, List.length_append, request, List.length_cons,
      List.length_nil] at ih ⊢
    omega

theorem moves_length (r : Nat) (us : List U) : (moves r us).length = us.length*r := by
  induction us with
  | nil => simp [moves]
  | cons u us ih =>
    simp only [moves, List.flatMap_cons, List.length_append, steps, List.length_replicate,
      List.length_cons] at ih ⊢
    rw [ih, Nat.succ_mul, Nat.add_comm]

variable [DecidableEq U]

theorem relay_length (us : List U) (c : U → Nat) (e : Nat) (sub : xs ⊆ us) :
    (relay us c (xs.zipIdx e)).length = xs.length*(us.length-1) := by
  induction xs generalizing e with
  | nil => simp [relay]
  | cons x xs ih =>
    have mem : x ∈ us := sub List.mem_cons_self
    have rest := ih (e+1) (fun {_} h ↦ sub (List.mem_cons_of_mem _ h))
    simp only [relay, List.zipIdx_cons, List.flatMap_cons, List.length_append, sendTo,
      List.length_map, List.length_erase_of_mem mem, List.length_cons] at rest ⊢
    rw [rest, Nat.succ_mul, Nat.add_comm]

theorem length (a b : U) (xs : List U) (p r : Nat) (watch : Watch) :
    (requests a b xs p r watch).length ≤ capacity xs.length p r + 1 := by
  have := setup_length a b xs p watch
  simp only [requests, session, List.length_append, send_length,
    relay_length _ _ _ (List.Subset.refl _), moves_length, expose,
    List.length_map, List.length_cons, capacity]
  rw [show xs.length+1+1-1 = xs.length+1 by omega, show xs.length+1+1 = xs.length+2 by omega]
  omega

theorem bound (a b : U) (xs : List U) (p r : Nat) (watch : Watch) (judge : Round.Judge U P n) :
    Game.QueryBound (player a b xs p r watch judge) (capacity xs.length p r + 1) :=
  (budget _ _).mono (length a b xs p r watch)

def branch (a b : U) (xs : List U) (s : Script U P n l h) :=
  player (lead a b s.side) (lead b a s.side) xs s.p s.r s.watch s.judge

def dynamic (a b : U) (xs : List U) (pick : Pick U P n l h) :
    Game.Player U (Archive.Response U P n)
  | .inl (.ready table) => branch a b xs (pick table) (.inl (.ready table))
  | _ => .stop false

theorem branch_bound (a b : U) (xs : List U) (s : Script U P n l h) :
    Game.QueryBound (branch a b xs s) (capacity xs.length l h + 1) := by
  apply (bound (lead a b s.side) (lead b a s.side) xs s.p s.r s.watch s.judge).mono
  unfold capacity
  have le : (xs.length + 2) * s.r.val ≤ (xs.length + 2) * h :=
    Nat.mul_le_mul_left _ (Nat.le_of_lt_succ s.r.isLt)
  omega

theorem dynamic_bound (a b : U) (xs : List U) (pick : Pick U P n l h) :
    Game.QueryBound (dynamic a b xs pick) (capacity xs.length l h + 1) := by
  intro reply
  unfold dynamic
  split
  · exact branch_bound _ _ _ _ _
  · trivial

variable (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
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
    Reached P (lead a b s.side) (lead b a s.side) xs s.p s.r s.watch t.dag t.log := by
  intro s _
  exact derived D f k s.p s.r s.watch (swap good s.side) w ω s.judge

theorem dynamic_original :
    let s := pick (D.initial ω.1)
    let t := D.controller.source.game.run (dynamic a b xs pick) k w ω
    Reached P (lead a b s.side) (lead b a s.side) xs s.p s.r s.watch t.dag t.log := by
  rw [← D.original]
  exact dynamic_derived D Data.unchanged k w ω good pick

theorem dynamic_scored (pos : 0 < k) (le : k ≤ (pick (D.initial ω.1)).r.val)
    (yes : (pick (D.initial ω.1)).judge = fun _ ↦ true) :
    let s := pick (D.initial ω.1)
    let t := (D.derived f).game.run (dynamic a b xs pick) k w ω
    let e := target s.p xs.length
    ∀ j < (a :: b :: xs).length, Screen.Accept k (e+j-1) t := by
  rw [actual]
  simp only [branch, yes]
  exact scored D f k _ _ _ (swap good _) w ω pos le

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast
