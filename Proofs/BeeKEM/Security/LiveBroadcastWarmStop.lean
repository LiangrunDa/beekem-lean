module

public import Proofs.BeeKEM.Security.LiveBroadcastWarmLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop

open Live.Wave IdealSecret Wide Wide.Select

variable {U : Type} {P : Suite}

open Cost (Tick)
open Proofs.BeeKEM.Security.Batch (Pair)

variable {m n p q r h u k : Nat}

abbrev Test (P : Suite) := P.SK → Tick Bool

def signal (test : Test P) : List (Pair P) → Tick Bool
  | [] => ⟨false,1⟩
  | (_,sk) :: _ => ⟨(test sk).value, (test sk).steps+2⟩

def group (width : Fin (m+1)) (late : Nat) : End (0 : All.People m) where
  second := All.second m
  others := (All.guests m).take width.val
  distinct := (All.distinct m).sublist
    (((List.take_sublist width.val (All.guests m)).cons_cons (All.second m)).cons_cons 0)
  late := late

theorem size (width : Fin (m+1)) (r : Nat) :
    (group width r).others.length = width.val := by
  simp only [group, List.length_take, All.size]
  exact min_eq_left (Nat.le_of_lt_succ width.isLt)

variable (test : Test P) (width : Fin (m+1)) (r : Nat)

def turn : Nat → List (Pair P) → Tick (Code P (0 : All.People m))
  | 0, _ => ⟨.finish (group (Fin.last m) (r+1)), 3⟩
  | j+1, held =>
    let result := signal test held
    ⟨if result.value then .finish (group width r) else Code.step (turn j), result.steps+4⟩

def program (p : Nat) : Program P (m+1) where
  founder := 0
  start _ := turn test width r p
  vote := id

def budget (m p r : Nat) := Broadcast.capacity m p (r+1)

theorem budget_poly {m p r : Nat → Nat} (pm : PolyBound m) (pp : PolyBound p)
    (pr : PolyBound r) : PolyBound (fun z ↦ budget (m z) (p z) (r z)) :=
  Broadcast.capacity_poly pm pp (pr.add (PolyBound.const 1))

theorem finish (w : Fin (m+1)) {d late : Nat} (low : d ≤ p) (le : late ≤ r+1) :
    ((group w late).stage d).budget ≤ budget m p r := by
  apply Stage.cap_mono _ _ low le
  change (group w late).others.length ≤ m
  rw [size]
  exact Nat.le_of_lt_succ w.isLt

theorem turn_fits (held : List (Pair P)) {d c : Nat} (room : d+c ≤ p) :
    (turn test width r c held).value.erase.Fits (budget m p r) d := by
  induction c generalizing d held with
  | zero => exact finish r (Fin.last m) room le_rfl
  | succ c ih =>
    dsimp only [turn]
    split
    · exact finish r width (by omega) (Nat.le_succ r)
    · exact fun xs ↦ ih xs (by omega)

theorem turn_speed (bound : ∀ s, (test s).steps ≤ u) (c : Nat) (held : List (Pair P)) :
    (turn test width r c held).steps ≤ u + 6 ∧
      (turn test width r c held).value.Within (u+6) := by
  induction c generalizing held with
  | zero => exact ⟨by change 3 ≤ _; omega, trivial⟩
  | succ c ih =>
    dsimp only [turn]
    constructor
    · cases held with
      | nil => change 1+4 ≤ _; omega
      | cons y =>
        change (test y.2).steps+2+4 ≤ _
        exact Nat.add_le_add_right (bound y.2) 6
    · split
      · trivial
      · exact ih

theorem valid (p : Nat) (bound : ∀ s, (test s).steps ≤ u) :
    (program test width r p).Valid (budget m p r) (u+6) :=
  ⟨fun _ held ↦ turn_fits test width r held (d := 0) (c := p) (Nat.zero_add p).le,
    fun _ held ↦ turn_speed test width r bound p held⟩

end Proofs.BeeKEM.Security.Live.Growing.RepeatedRecovery.Broadcast.CommonRound.Roster.Warm.Stop
