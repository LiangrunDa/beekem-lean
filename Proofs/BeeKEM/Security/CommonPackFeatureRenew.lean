module

public import Proofs.BeeKEM.Security.CommonPackFeatureFamily
public import Proofs.BeeKEM.Security.PhaseRenewCover

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature

open Phase.Renew (turn leaked consume left Recent recent_iff)
open Phase

namespace Recovery

variable {m q d : Nat} {xs : List (Query (User m))} (x : User m)

def advance (state : Option Nat) (r : Query (User m)) : Option Nat :=
  if leaked x r then some 0 else if turn x r then state.map Nat.succ else state

def since (xs : List (Query (User m))) : Option Nat := xs.foldl (advance x) none

def remaining (d : Nat) : Option Nat → Nat
  | none => 0
  | some n => d - n

theorem advance_eq (d : Nat) (state : Option Nat) (r : Query (User m)) :
    remaining d (advance x state r) = consume x d (remaining d state) r := by
  unfold advance consume
  cases state <;> split_ifs <;> simp [remaining]
  omega

theorem remaining_eq (d : Nat) (state : Option Nat) (xs : List (Query (User m))) :
    remaining d (xs.foldl (advance x) state) = left x d (remaining d state) xs := by
  induction xs generalizing state with
  | nil => rfl
  | cons r xs ih => rw [List.foldl_cons,ih,advance_eq]; rfl

theorem recent_since : Recent x d xs ↔ ∃ n, since x xs = some n ∧ n < d := by
  rw [recent_iff,← show remaining d (since x xs) = left x d 0 xs from remaining_eq x d none xs]
  cases since x xs <;> simp [remaining]

theorem advance_le (state : Option Nat) (r : Query (User m)) :
    (advance x state r).getD 0 ≤ state.getD 0 + 1 := by
  unfold advance
  cases state <;> split_ifs <;> simp

theorem since_le (xs : List (Query (User m))) : (since x xs).getD 0 ≤ xs.length := by
  suffices ∀ state : Option Nat,
      (xs.foldl (advance x) state).getD 0 ≤ state.getD 0 + xs.length by
    simpa [since] using this none
  induction xs with
  | nil => exact fun _ ↦ le_rfl
  | cons r xs ih =>
    intro state
    rw [List.foldl_cons,List.length_cons]
    exact (ih _).trans (by have := advance_le x state r; omega)

def counter (q : Nat) (xs : List (Query (User m))) : Fin (q+2) :=
  match since x xs with
  | none => 0
  | some n => ⟨min n q + 1,by omega⟩

theorem counter_recent (len : xs.length ≤ q) :
    (0 < (counter x q xs).val ∧ (counter x q xs).val ≤ d) ↔ Recent x d xs := by
  have bound := (since_le x xs).trans len
  rw [recent_since,counter]
  cases eq : since x xs with
  | none => simp
  | some n =>
    rw [eq] at bound
    simp only [Option.getD_some] at bound
    simp [Nat.min_eq_left bound]

abbrev width (m q : Nat) := (m+1)*(q+2)+1

def encode (q : Nat) (xs : List (Query (User m))) : Fin (width m q) :=
  (finProdFinEquiv (x,counter x q xs)).succ

def feature (m q : Nat) : Feature m q (width m q) where
  get _ ys := match ys.getLast? with
    | some (.update a _) => encode a q ys.dropLast
    | _ => 0

theorem feature_update {s : Slot q} (serial : Serial 1 xs)
    (up : Query.update x (s.val+1) ∈ xs) :
    (feature m q).get s (throughRow s xs) = encode x q (beforeRow s xs) := by
  rw [serial.through_eq up rfl]
  simp [feature]

def select (R : Renew.Policy m) (s : Slot q) (w : Fin (width m q)) : Bool :=
  if s.val+1 ≤ R.cut then true else
    Fin.cases false (fun i ↦
      let p : User m × Fin (q+2) := finProdFinEquiv.symm i
      match R.allowance p.1 with
      | none => true
      | some cap => decide (0 < p.2.val ∧ p.2.val ≤ cap)) w

theorem select_encode (R : Renew.Policy m) (s : Slot q) (len : xs.length ≤ q) :
    select R s (encode x q xs) =
      if s.val+1 ≤ R.cut then true else
        match R.allowance x with
        | none => true
        | some cap => decide (0 < left x cap 0 xs) := by
  simp only [select,encode,Fin.cases_succ,Equiv.symm_apply_apply]
  split
  · rfl
  cases R.allowance x with
  | none => rfl
  | some cap =>
    rw [Bool.eq_iff_iff]
    simp only [decide_eq_true_eq,counter_recent x len,recent_iff]

theorem select_eq (R : Renew.Policy m) (s : Slot q) (len : xs.length ≤ q+1) :
    select R s ((feature m q).get s xs) = Renew.read R s xs := by
  have bound : xs.dropLast.length ≤ q := by rw [List.length_dropLast]; omega
  simp only [feature,Renew.read]
  cases xs.getLast? with
  | none => simp [select]
  | some r =>
    cases r <;> first | exact select_encode _ R s bound | simp [select]

theorem width_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ width (m z) (q z)) :=
  let one := PolyBound.const 1
  ((pm.add one).mul (pq.add (PolyBound.const 2))).add one

end Recovery
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature
