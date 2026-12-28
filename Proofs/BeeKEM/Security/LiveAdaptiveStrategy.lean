module

public import Proofs.BeeKEM.Security.LiveAdaptiveEdit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

variable {n h : Nat} [DecidableEq U] {a b : U} {xs : List U}

structure Decisions (U : Type) (P : Suite) (n h : Nat) where
  lock : U → Bool
  read : Choice U P n
  rotations : List (Response U P n) → Fin (h+1)
  guess : Round.Judge U P n

def initial (a b : U) (xs : List U) (p : Nat) (watch : Watch) : List (Request U) :=
  let us := a :: b :: xs
  let e := target p xs.length
  let ctr := counter a e
  setup a b p watch xs ++ (send ctr us ++ relay us ctr (us.zipIdx e))

def remaining (us : List U) (r : Fin (h+1)) : List (Request U) := moves r.val us ++ expose us

def player (a b : U) (xs : List U) (p : Nat) (watch : Watch) (s : Decisions U P n h) :
    Game.Player U (Response U P n) :=
  fun hello ↦ execute s.lock s.read (after s.rotations (remaining (a :: b :: xs)) s.guess)
    (initial a b xs p watch) [hello]

variable (a b xs) (p : Nat) (watch : Watch)

theorem split (r : Fin (h+1)) : initial a b xs p watch ++ remaining (a :: b :: xs) r =
    requests a b xs p r.val watch := by
  simp only [requests, session, initial, remaining, List.append_assoc]

omit [DecidableEq U] in
theorem length (r : Fin (h+1)) :
    (remaining (a :: b :: xs) r).length ≤
      (remaining (a :: b :: xs) (Fin.last h)).length := by
  simp only [remaining, List.length_append, moves_length, Fin.val_last]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_lt_succ r.isLt)) _

theorem bound (s : Decisions U P n h) :
    Game.QueryBound (player a b xs p watch s) (Broadcast.capacity xs.length p h + 1) := by
  intro hello
  let us := a :: b :: xs
  let total := (remaining us (Fin.last h)).length
  have late (ys : List (Response U P n)) :
      (after s.rotations (remaining us) s.guess ys).Within total := by
    have limited := perform_within (tail := fun hs ↦ .stop (s.guess hs)) (q := 0)
      (fun _ ↦ True.intro) (remaining us (s.rotations ys)) ys
    rw [Nat.zero_add] at limited
    exact limited.mono (length a b xs _)
  apply (execute_within s.lock s.read late (initial a b xs p watch) [hello]).mono
  rw [Nat.add_comm, show total = _ from rfl, ← List.length_append, split]
  exact Broadcast.length a b xs p h watch

section Path

variable {Ω S : Type} (s : Decisions U P n h) (G : Game U Ω S (Response U P n))
    (k : Nat) (w : Nat → Bool) (ω : Ω)

theorem selected :
    let A := player a b xs p watch s
    ∃ fixed prior, List.Forall₂ (Route s.lock) (initial a b xs p watch) fixed ∧
      let B := Growing.play (fixed ++ remaining (a :: b :: xs) (s.rotations prior)) s.guess
      G.run A k w ω = G.run B k w ω ∧ G.finalState A k w ω = G.finalState B k w ω := by
  let x := G.init k ω
  exact freeze G k w ω s.lock s.read s.rotations (remaining (a :: b :: xs)) s.guess
    x.1 0 (initial a b xs p watch) [x.2]

end Path

variable {a b xs} {Ω : Type} (D : Data U Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : SingleChallenge.Coins Ω (Bits n))
    (good : (a :: b :: xs).Nodup) (s : Decisions U P n h)

structure Path (a b : U) (xs : List U) (p : Nat) (watch : Watch) (s : Decisions U P n h)
    (t : Transcript U) : Prop where
  reached : ∃ prior full, Reached P a b xs p (s.rotations prior) watch t.dag full ∧
    Changes s.lock full t.log
  guessed : ∃ rs, t.guess = s.guess rs

include good

theorem derived :
    let A := player a b xs p watch s
    let t := (D.derived f).game.run A k w ω
    Path a b xs p watch s t := by
  intro A t
  obtain ⟨fixed, prior, route, same, _⟩ := selected a b xs p watch s (D.derived f).game k w ω
  let r := s.rotations prior
  obtain ⟨g, d, history, _, trace⟩ := run (D.publicInputs ω.1) k p r.val watch good
  rw [← split a b xs p watch r] at trace
  obtain ⟨ys, openTrace, edits⟩ := routed (D.publicInputs ω.1) k route
    (remaining (a :: b :: xs) r) trace
  have eq := openTrace.derived ω.2 w D f ω.1 s.guess
  let z := rolled (D.publicInputs ω.1) r.val d (a :: b :: xs)
  have dag : t.dag = z.net.dag := (congrArg Transcript.dag same).trans (congrArg Transcript.dag eq)
  have logged : t.log = ys := (congrArg Transcript.log same).trans (congrArg Transcript.log eq)
  refine ⟨⟨prior, log a b xs p r.val watch z, ?_, ⟨?_⟩⟩, ?_⟩
  · rw [dag]; exact history.reached
  · rw [logged]; exact edits
  · exact ⟨_, (congrArg Transcript.guess same).trans (congrArg Transcript.guess eq)⟩

theorem original : Path a b xs p watch s
    (D.controller.source.game.run (player a b xs p watch s) k w ω) := by
  rw [← D.original]
  exact derived p watch D Data.unchanged k w ω good s

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive
