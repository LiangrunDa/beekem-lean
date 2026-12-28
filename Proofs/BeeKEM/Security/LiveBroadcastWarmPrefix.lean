module

public import Proofs.BeeKEM.Security.LiveBroadcastWarm

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n q h d : Nat} {a : User m}

def watch : Watch := fun _ ↦ true

theorem observe_all (p : Nat) : observe p watch = watch := by
  funext j
  simp only [watch, observe, Bool.or_true]

def front (a : User m) (d : Nat) := warm a watch (d+1)

theorem front_next (a : User m) (d : Nat) :
    front a (d+1) = front a d ++ [.update a, .compromise a] := by
  rw [front, warm, front, List.append_assoc]
  rfl

theorem front_length (a : User m) (d : Nat) : (front a d).length = 2*d+3 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [front_next, List.length_append, ih]
    simp only [List.length_cons, List.length_nil]
    omega

theorem setup_shape (a b : User m) (xs : List (User m)) (p : Nat) :
    ∃ rest, RepeatedRecovery.setup a b p watch xs = front a p ++ rest := by
  induction xs with
  | nil =>
    simp only [RepeatedRecovery.setup, base, observe_all, List.append_assoc]
    exact ⟨_,rfl⟩
  | cons y ys ih =>
    obtain ⟨rs, eq⟩ := ih
    rw [RepeatedRecovery.setup, eq, List.append_assoc]
    exact ⟨_,rfl⟩

namespace Outcome

variable (z : Outcome a)

def first := Adaptive.initial a z.last.second z.last.others z.early watch

theorem shape (le : d ≤ z.early) : ∃ rs, z.first = front a d ++ rs := by
  have base : ∃ rs, z.first = front a z.early ++ rs := by
    obtain ⟨rs, eq⟩ := setup_shape a z.last.second z.last.others z.early
    simp only [first, Adaptive.initial, eq, List.append_assoc]
    exact ⟨_,rfl⟩
  induction le using Nat.decreasingInduction with
  | self => exact base
  | of_succ d _ ih =>
    obtain ⟨rs, eq⟩ := ih
    rw [eq, front_next, List.append_assoc]
    exact ⟨_,rfl⟩

def rest (d : Nat) := z.first.drop (front a d).length

theorem split (le : d ≤ z.early) : z.first = front a d ++ z.rest d := by
  obtain ⟨rs, eq⟩ := z.shape le
  rw [rest, eq, List.drop_left]

theorem next (lt : d < z.early) :
    z.rest d = .update a :: .compromise a :: z.rest (d+1) := by
  have eq := z.split lt
  rw [front_next, List.append_assoc] at eq
  exact List.append_cancel_left ((z.split lt.le).symm.trans eq)

theorem initial : z.first = .create a [] :: .update a :: .compromise a :: z.rest 0 :=
  z.split (Nat.zero_le _)

variable (P : Suite) (n : Nat) (vote : Bool → Bool)

def routine := Machine.routine P n a z.last.second z.last.others z.early z.last.late watch vote

def cap := (Adaptive.remaining (a :: z.last.second :: z.last.others)
  (Fin.last z.last.late)).length

theorem extensions (ys) : ((z.routine P n vote).extend ys).value.length ≤ z.cap := by
  have ok := Machine.correct P n a z.last.second z.last.others z.early z.last.late watch vote
  unfold routine
  rw [ok.extend]
  exact Adaptive.Individual.finish_length _ _

theorem cost : z.first.length + z.cap ≤ z.stage.budget+1 := by
  rw [first, cap, ← List.length_append, Adaptive.split]
  exact Broadcast.length _ _ _ _ _ _

theorem compiled (fits : z.stage.budget ≤ q) :
    (z.stage.run P n vote).player (q+1) =
      fun hello ↦ perform (Machine.finish (z.routine P n vote)) z.first [hello] :=
  Machine.compiled (z.routine P n vote) (z.extensions P n vote)
    (z.cost.trans (Nat.succ_le_succ fits))

end Outcome
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm
