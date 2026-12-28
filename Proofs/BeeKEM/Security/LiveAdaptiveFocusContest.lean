module

public import Proofs.BeeKEM.Security.LiveAdaptiveFocusRead

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered

open Live.Wave IdealSecret

variable {U : Type} {P : Suite}

open Wide

variable {n m : Nat} {us : List U}

theorem send_slot (c : U → Nat) (tail : List (Request U))
    (j : Nat) (lt : j < us.length) :
    (send c us ++ tail)[2*j+1]? = some (.challenge us[j] (c us[j])) := by
  induction us generalizing j with
  | nil => contradiction
  | cons u us ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [show 2 * (j+1) + 1 = 2 * j + 1 + 2 by omega]
      exact ih j (Nat.lt_of_succ_lt_succ lt)

def fixed (us : List U) (r : Nat) (guess : Round.Judge U P n) : Rules U P n :=
  ⟨fun _ _ _ ↦ true, perform (fun h ↦ .stop (guess h)) (remaining us (Fin.last r))⟩

theorem fixed_uniform (us : List U) (r : Nat) (guess : Round.Judge U P n) :
    Uniform us (fixed us r guess).tail := by
  intro v can hs
  refine (Only.perform ?_ guess hs).follows can
  intro req hit
  rcases List.mem_append.mp hit with rotations | snapshots
  · obtain ⟨u, _, taken⟩ := List.mem_flatMap.mp rotations
    obtain ⟨_, rfl⟩ := List.mem_replicate.mp taken
    trivial
  · obtain ⟨u, mem, rfl⟩ := List.mem_map.mp snapshots
    exact mem

theorem fixed_play (us : List U) (r : Nat) (guess : Round.Judge U P n)
    (rs : List (Request U)) (hs : List (Response U P n)) :
    perform (fun h ↦ .stop (guess h)) (rs ++ remaining us (Fin.last r)) hs =
      execute (fun _ ↦ false) (fixed us r guess).read (fixed us r guess).tail rs hs := by
  induction rs generalizing hs with
  | nil => rfl
  | cons req rs ih =>
    have same : choose (fun _ ↦ false) (fixed us r guess).read hs req = req := by
      cases req <;> rfl
    simp only [List.cons_append, perform, execute, same]
    exact congrArg (Strategy.ask req) (funext fun _ ↦ ih _)

variable [DecidableEq U] (a b : U) (xs : List U) (p r : Nat) (watch : Watch)

def spot (j : Nat) := (setup a b p watch xs).length + (2*j+1)

theorem challenge_slot (j : Nat) (lt : j < (a :: b :: xs).length) :
    let u := (a :: b :: xs)[j]
    (requests a b xs p r watch)[spot a b xs p watch j]? =
      some (.challenge u (counter a (target p xs.length) u)) := by
  simp only [requests, session, List.append_assoc, spot]
  rw [List.getElem?_append_right (Nat.le_add_right _ _), Nat.add_sub_cancel_left]
  exact send_slot _ _ j lt

def ballot (j : Nat) (vote : Bits n → Bool) : Round.Judge U P n :=
  inspect (spot a b xs p watch j + 1) vote

def contest (j : Nat) (vote : Bits n → Bool) : Game.Player U (Response U P n) :=
  Broadcast.player a b xs p r watch (ballot a b xs p watch j vote)

theorem contest_reads (j : Fin (a :: b :: xs).length) (vote : Bits n → Bool) :
    Public.Reads (selected (focus (a :: b :: xs)[j.val]))
      (contest (P := P) a b xs p r watch j.val vote) :=
  reads_spot (challenge_slot _ _ _ _ _ _ j.val j.isLt) (by simp [selected, focus]) vote

theorem contest_bound (j : Nat) (vote : Bits n → Bool) :
    Game.QueryBound (contest (P := P) a b xs p r watch j vote)
      (Broadcast.capacity xs.length p r + 1) :=
  fun hello ↦ (Growing.budget (requests a b xs p r watch)
    (ballot a b xs p watch j vote) hello).mono (Broadcast.length a b xs p r watch)

variable {a b : User m} {xs : List (User m)}

theorem contest_restricted (good : (a :: b :: xs).Nodup) (j : Fin (a :: b :: xs).length)
    (vote : Bits n → Bool) :
    Restricted (single a xs.length j.val) (selected (focus (a :: b :: xs)[j.val]))
      (contest (P := P) a b xs p r watch j.val vote) := by
  let guess : Round.Judge (User m) P n := ballot a b xs p watch j.val vote
  let us := a :: b :: xs
  refine ⟨contest_reads _ _ _ _ _ _ j vote, fun pk ↦ ⟨a,b,xs,p,watch,fixed us r guess,
    good, assigned_single good j, Uniform.observable _ _ _ _ _ _ (fixed_uniform us r guess), ?_⟩⟩
  unfold contest Broadcast.player Growing.play Continuation.player
  rw [← show initial a b xs p watch ++ remaining us (Fin.last r) = requests a b xs p r watch from
    Adaptive.split _ _ _ _ _ (Fin.last r)]
  exact fixed_play us r guess _ _

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.Adaptive.Continuation.Filtered
