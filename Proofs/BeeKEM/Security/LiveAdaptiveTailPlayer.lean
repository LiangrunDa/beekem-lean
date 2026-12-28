module

public import Proofs.BeeKEM.Security.LiveAdaptiveTailSafe

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n h : Nat}

structure Plan (U : Type) (h : Nat) where
  count : U → Fin (h+1)
  expose : U → Bool

def Plan.times (s : Plan U h) (u : U) := (s.count u).val

structure Rules (U : Type) (P : Suite) (n h : Nat) where
  read : Choice U P n
  late : List (Response U P n) → Plan U h
  guess : Round.Judge U P n

def finish (us : List U) (s : Plan U h) :=
  moves s.times us ++ expose (us.filter s.expose)

theorem finish_length (us : List U) (s : Plan U h) :
    (finish us s).length ≤ (remaining us (Fin.last h)).length := by
  have le : (moves s.times us).length ≤ us.length * h := by
    induction us with
    | nil => simp [moves]
    | cons x xs ih =>
      have limit := (s.count x).isLt
      change (steps x (s.times x) ++ moves s.times xs).length ≤ _
      rw [List.length_cons, Nat.succ_mul, List.length_append]
      simp only [steps, List.length_replicate, Plan.times]
      omega
  simp only [finish, remaining, Fin.val_last, List.length_append, expose,
    List.length_map, Broadcast.moves_length]
  exact Nat.add_le_add le (List.length_filter_le _ _)

variable [DecidableEq U] (a b : U) (xs : List U) (p : Nat) (watch : Watch)
    (s : Rules U P n h)

def player : Game.Player U (Response U P n) :=
  fun hello ↦ execute (fun _ ↦ false) s.read (after s.late (finish (a :: b :: xs)) s.guess)
    (initial a b xs p watch) [hello]

theorem bound : Game.QueryBound (player a b xs p watch s) (Broadcast.capacity xs.length p h + 1) := by
  intro hello
  let us := a :: b :: xs
  let total := (remaining us (Fin.last h)).length
  have late (ys : List (Response U P n)) :
      (after s.late (finish us) s.guess ys).Within total := by
    have limited := perform_within (tail := fun hs ↦ .stop (s.guess hs)) (q := 0)
      (fun _ ↦ True.intro) (finish us (s.late ys)) ys
    rw [Nat.zero_add] at limited
    exact limited.mono (finish_length us _)
  apply (execute_within (fun _ ↦ false) s.read late (initial a b xs p watch) [hello]).mono
  rw [Nat.add_comm, show total = _ from rfl, ← List.length_append, split]
  exact Broadcast.length a b xs p h watch

variable {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n) (x : Ω)
    (k : Nat) (t : Nat → Bits n) (w : Nat → Bool)

theorem online_log :
    let I := D.publicInputs x
    let out := output D f x
    let z := online I k out t w (fun _ ↦ false) s.read (none, ∅) 0 [.inl (.ready I.initial)]
      (initial a b xs p watch)
    let path := z.1 ++ finish (a :: b :: xs) (s.late z.2)
    Public.visible ((D.derived f).game.run (player a b xs p watch s) k w (x,t)) =
      ⟨Public.graph (feed I k (none, ∅) path), record I k (none, ∅) path,
        s.guess (.inl (.ready I.initial) :: responses I k out t w (none, ∅) 0 path), false⟩ := by
  rw [D.derived_tree, Public.Inputs.tree, player, online_eval, Growing.eval]
  rfl

theorem selected :
    let G := (D.derived f).game
    let A := player a b xs p watch s
    ∃ fixed prior, List.Forall₂ (Route (fun _ ↦ false)) (initial a b xs p watch) fixed ∧
      let B := Growing.play (fixed ++ finish (a :: b :: xs) (s.late prior)) s.guess
      G.run A k w (x,t) = G.run B k w (x,t) ∧
      G.finalState A k w (x,t) = G.finalState B k w (x,t) := by
  let st := (D.derived f).game.init k (x,t)
  exact freeze (D.derived f).game k w (x,t) (fun _ ↦ false) s.read s.late
    (finish (a :: b :: xs)) s.guess st.1 0 (initial a b xs p watch) [st.2]

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Individual
