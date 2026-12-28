module

public import Proofs.BeeKEM.Security.LiveBroadcastCommonRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Adaptive Adaptive.Continuation

variable {m n q p more k : Nat} {a b : User m} {xs : List (User m)} {watch : Watch}
    {A : Player P n m}

def Last (a b : U) (xs : List U) (p : Nat) (s : Rules U P n) [DecidableEq U] : Prop :=
  let u := (a :: b :: xs)[xs.length+1]'(by simp)
  ∀ ys, s.read u (counter a (target p xs.length) u) ys = true

def Policy (a : User m) (p more : Nat) (A : Player P n m) : Prop :=
  ∀ pk, ∃ b xs watch, ∃ s : Rules (User m) P n,
    (a :: b :: xs).Nodup ∧ xs.length = more ∧ Last a b xs p s ∧ Observable a b xs p watch s ∧
    A (.inl (.ready pk)) = Continuation.player a b xs p watch s (.inl (.ready pk))

theorem policy (good : (a :: b :: xs).Nodup) {s : Rules (User m) P n}
    (last : Last a b xs p s) (ok : Observable a b xs p watch s) :
    Policy a p xs.length (Continuation.player a b xs p watch s) :=
  fun _ ↦ ⟨b,xs,watch,s,good,rfl,last,ok,rfl⟩

theorem fixed_policy (good : (a :: b :: xs).Nodup) (p r : Nat) (watch : Watch)
    (guess : Round.Judge (User m) P n) :
    Policy a p xs.length (Broadcast.player a b xs p r watch guess) := by
  let us := a :: b :: xs
  refine fun pk ↦ ⟨b,xs,watch,Filtered.fixed us r guess,good,rfl,fun _ ↦ rfl,
    Uniform.observable _ _ _ _ _ _ (Filtered.fixed_uniform us r guess), ?_⟩
  unfold Broadcast.player Growing.play Continuation.player
  rw [← show Adaptive.initial a b xs p watch ++ remaining us (Fin.last r) =
    requests a b xs p r watch from Adaptive.split _ _ _ _ _ (Fin.last r)]
  exact Filtered.fixed_play us r guess _ _

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
    (x : Ω) (t : Nat → Bits n) (w : Nat → Bool) (k : Nat)

theorem Policy.range (ok : Policy a p more A) :
    Range a p more ((D.derived f).game.run A k w (x,t)) := by
  obtain ⟨b, xs, watch, s, good, rfl, last, obs, eq⟩ := ok (D.initial x)
  have actual : (D.derived f).game.run A k w (x,t) =
      (D.derived f).game.run (Continuation.player a b xs p watch s) k w (x,t) :=
    congrArg ((D.derived f).game.execute k (x,t) w 0 ((D.derived f).game.init k (x,t)).1) eq
  rw [actual]
  obtain ⟨_, _, _, _, _, trace⟩ := Continuation.derived D f x t k w p watch s good obs
  have hit := asked k t w D f x p watch s good (xs.length+1) (by simp) last
  refine ⟨⟨_,_,hit⟩, ?_, ?_⟩
  · intro u c e ask
    obtain ⟨first, bound, _⟩ := List.mem_zipIdx (trace.member ask)
    rw [List.length_cons, List.length_cons] at bound
    unfold edge
    omega
  · intro q i hi
    apply trace.interval
    rw [hi]
    exact hit.1

theorem Policy.chosen (ok : Policy a p more A) (room : edge p more ≤ q+1) :
    let tr := Public.visible ((D.derived f).game.run A k w (x,t))
    Game.Accept k true tr → (menu a p more q).chosen k (Common.all m) tr = true := by
  intro tr score
  have h : Range a p more tr := by
    obtain ⟨hit, bounds, recover⟩ := ok.range D f x t w k
    exact ⟨hit,bounds,recover⟩
  exact h.chosen room (Timing.actual_derived D k (x,t) w A f) score.1
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound
