module

public import Proofs.BeeKEM.Security.LiveBroadcastRosterFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

structure Team (m : Nat) where
  founder : User m
  second : User m
  others : List (User m)
  distinct : (founder :: second :: others).Nodup

variable {m n q : Nat}

namespace Team

theorem size (us : Team m) : us.others.length + 2 ≤ m + 1 := by
  simpa only [List.length_cons, User, Fintype.card_fin] using us.distinct.length_le_card

def arrange (order : Equiv.Perm (All.People m)) (size : Fin (m+1)) : Team (m+1) where
  founder := order 0
  second := order (All.second m)
  others := ((All.guests m).take size.val).map order
  distinct :=
    ((All.distinct m).sublist
      (((List.take_sublist size.val (All.guests m)).cons_cons (All.second m)).cons_cons 0)).map
      order.injective

theorem width (order : Equiv.Perm (All.People m)) (size : Fin (m+1)) :
    (arrange order size).others.length = size.val := by
  simp only [arrange, List.length_map, List.length_take, All.size]
  exact min_eq_left (Nat.le_of_lt_succ size.isLt)

def headed (a : User (m+1)) (size : Fin (m+1)) := arrange (Equiv.swap 0 a) size

theorem owner (a : User (m+1)) (size : Fin (m+1)) : (headed a size).founder = a :=
  Equiv.swap_apply_left _ _

end Team

structure Stage (m : Nat) where
  members : Team m
  early : Nat
  late : Nat
  watch : Watch

namespace Stage

def window (s : Stage m) : Window m := ⟨s.members.founder, s.early, s.members.others.length⟩

def budget (s : Stage m) := Broadcast.capacity s.members.others.length s.early s.late

theorem room (s : Stage m) (le : s.budget ≤ q) : edge s.early s.members.others.length ≤ q+1 :=
  (capacity _ _ s.late).trans (Nat.succ_le_succ le)

theorem size (s : Stage m) : s.members.others.length ≤ s.budget := by
  unfold budget Broadcast.capacity
  omega

theorem late_le (s : Stage m) : s.late ≤ s.budget := by
  have le : s.late ≤ (s.members.others.length+2)*s.late := Nat.le_mul_of_pos_left _ (by omega)
  unfold budget Broadcast.capacity
  omega

theorem cap_mono {b r p : Nat} (s : Stage m) (width : s.members.others.length ≤ b)
    (early : s.early ≤ p) (late : s.late ≤ r) :
    s.budget ≤ Broadcast.capacity b p r := by
  unfold budget Broadcast.capacity
  gcongr

theorem price (s : Stage m) (le : s.budget ≤ q) :
    Machine.total s.members.others.length s.late (q+1) ≤ Machine.total q q (q+1) := by
  have a := s.size.trans le
  have b := s.late_le.trans le
  unfold Machine.total Machine.price Machine.buildPrice Machine.batchPrice Machine.readPrice
  gcongr

def run (P : Suite) (n : Nat) (s : Stage m) (vote : Bool → Bool) :=
  Machine.run P n s.members.founder s.members.second s.members.others s.early s.late s.watch vote

theorem policy (P : Suite) (n : Nat) (s : Stage m) (vote : Bool → Bool) (le : s.budget ≤ q) :
    CommonRound.Policy s.window.founder s.window.early s.window.more
      ((run P n s vote).player (q+1)) :=
  Machine.run_policy _ _ _ _ _ _ s.members.distinct (Nat.succ_le_succ le)

end Stage
end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster
