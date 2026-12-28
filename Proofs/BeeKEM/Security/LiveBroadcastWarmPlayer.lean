module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmPrefix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}

def inspect : Response (User m) P n → List (Pair P)
  | .inl (.snapshot s) => s.held
  | _ => []

def Outcome.tail (z : Outcome a) (vote : Bool → Bool) (d : Nat) : Wave.Tail (User m) P (n+1) :=
  perform (Machine.finish (z.routine P n vote)) (z.rest d)

def Rule.run (vote : Bool → Bool) : Rule P a → Nat → Wave.Tail (User m) P (n+1)
  | .finish entry, j => (Outcome.mk j entry).tail vote j
  | .again next, j => fun hs ↦ .ask (.update a) fun y ↦ .ask (.compromise a) fun z ↦
    (next (inspect z)).run vote (j+1) (hs ++ [y,z])

def player (n : Nat) (plan : Policy P a) (vote : Bool → Bool) : Player P (n+1) m
  | .inl (.ready keys) => .ask (.create a []) fun c ↦ .ask (.update a) fun y ↦
    .ask (.compromise a) fun z ↦ (plan keys (inspect z)).run vote 0 [.inl (.ready keys),c,y,z]
  | _ => .stop false

variable (vote : Bool → Bool)

theorem Outcome.tail_within (z : Outcome a) (le : d ≤ z.early)
    (fits : z.stage.budget ≤ q) (hs : List (Response (User m) P (n+1))) :
    (z.tail vote d hs).Within (q+1 - (2*d+3)) := by
  have cost := z.cost.trans (Nat.succ_le_succ fits)
  rw [z.split le, List.length_append, front_length] at cost
  have cap (ys) : (Machine.finish (z.routine P n vote) ys).Within z.cap := by
    have done := perform_within (q := 0)
      (tail := fun h ↦ .stop (((z.routine P n vote).test h).value)) (fun _ ↦ True.intro)
      (((z.routine P n vote).extend ys).value) ys
    rw [Nat.zero_add] at done
    exact done.mono (z.extensions P n vote ys)
  exact (perform_within cap (z.rest d) hs).mono (by omega)

theorem Rule.budget (r : Rule P a) (ok : r.Fits q d) : 2*d+3 ≤ q+1 := by
  let read : Reports P := fun _ ↦ []
  let z := Rule.resolve read r d
  have cost : z.first.length + z.cap ≤ q+1 := z.cost.trans (Nat.succ_le_succ (r.covered read d ok))
  rw [z.split (r.early read d), List.length_append, front_length] at cost
  omega

theorem Rule.bound (r : Rule P a) (ok : r.Fits q d)
    (hs : List (Response (User m) P (n+1))) :
    (r.run vote d hs).Within (q+1 - (2*d+3)) := by
  induction r generalizing d hs with
  | finish entry => exact Outcome.tail_within vote ⟨d,entry⟩ le_rfl ok hs
  | again next ih =>
    have enough := (next []).budget (ok [])
    rw [show q+1 - (2*d+3) = q+1 - (2*(d+1)+3) + 2 by omega]
    exact fun _ z ↦ ih (inspect z) (ok _) _

theorem bound (plan : Policy P a) (ok : Fits q plan) (n : Nat) :
    Game.QueryBound (player n plan vote) (q+1) := by
  intro hello
  unfold player
  split
  · rename_i keys
    have enough := (plan keys []).budget (ok _ _)
    rw [show q+1 = q+1 - (2*0+3) + 3 by omega]
    exact fun _ _ z ↦ (plan keys (inspect z)).bound vote (ok _ _) _
  · trivial

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
