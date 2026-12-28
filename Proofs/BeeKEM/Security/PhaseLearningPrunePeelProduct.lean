module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePeel

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

variable {m q W n d k B : Nat}

structure Odds (d : Nat) where
  weight : Fin d → Bool → Nat
  positive : ∀ c, 0 < weight c false + weight c true

abbrev Gate (d : Nat) := Fin d → Bool → Bool
abbrev Panel (n d : Nat) := Fin n → Gate d

def restrict (R : Panel n d) (c : Fin d) (a : Active n) (b : Bool) : Active n :=
  fun i ↦ a i && R i c b

variable (w : Odds d)

def total (c : Fin d) : Nat := w.weight c false + w.weight c true

def goodBit (G : Gate d) (c : Fin d) :=
  w.weight c false * bit (G c false) + w.weight c true * bit (G c true)

def product (G : Gate d) (xs : List (Fin d)) := (xs.map (goodBit w G)).prod

def denom (xs : List (Fin d)) := (xs.map (total w)).prod

theorem denom_pos (xs : List (Fin d)) : 0 < denom w xs := by
  induction xs with
  | nil => exact Nat.zero_lt_one
  | cons c xs ih => exact Nat.mul_pos (w.positive c) ih

variable (R : Panel n d) (c : Fin d) (xs : List (Fin d)) (a : Active n)

def mass := ∑ i, bit (a i) * product w (R i) xs

def side : Bool := decide
  (mass w R xs (restrict R c a false) ≤ mass w R xs (restrict R c a true))

def step := restrict R c a (side w R c xs a)

def play : List (Fin d) → Selector n
  | [], a => a
  | x::ys, a => play ys (step w R x ys a)

theorem split :
    mass w R (c::xs) a =
      w.weight c false * mass w R xs (restrict R c a false) +
      w.weight c true * mass w R xs (restrict R c a true) := by
  simp only [mass,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [product,List.map_cons,List.prod_cons,goodBit,restrict]
  cases a i <;> cases R i c false <;> cases R i c true <;> simp [bit,Nat.add_mul]

theorem step_mass : mass w R (c::xs) a ≤ total w c * mass w R xs (step w R c xs a) := by
  rw [split,total,Nat.add_mul]
  unfold step side
  by_cases le : mass w R xs (restrict R c a false) ≤ mass w R xs (restrict R c a true)
  · rw [decide_eq_true le]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _
  rw [decide_eq_false le]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (le_of_not_ge le)) _

theorem play_mass : mass w R xs a ≤ denom w xs * size (play w R xs a) := by
  induction xs generalizing a with
  | nil => simp [mass,product,denom,play,size]
  | cons x ys ih =>
    rw [show denom w (x::ys) = total w x * denom w ys from rfl, Nat.mul_assoc,play]
    exact (step_mass w R x ys a).trans (Nat.mul_le_mul_left _ (ih _))

theorem survives {i : Fin n} (ok : play w R xs a i = true) : a i = true := by
  induction xs generalizing a with
  | nil => exact ok
  | cons _ _ ih => exact ((Bool.and_eq_true ..).mp (ih _ ok)).1

theorem both {i j : Fin n} (left : play w R xs a i = true)
    (right : play w R xs a j = true) (used : c ∈ xs) :
    ∃ b, R i c b = true ∧ R j c b = true := by
  induction xs generalizing a with
  | nil => contradiction
  | cons x ys ih =>
    rcases List.mem_cons.mp used with first | later
    · subst x
      have l := survives w R ys (step w R c ys a) left
      have r := survives w R ys (step w R c ys a) right
      exact ⟨_,((Bool.and_eq_true ..).mp l).2,((Bool.and_eq_true ..).mp r).2⟩
    exact ih _ left right later

theorem gain (large : ∀ i, a i = true → denom w xs ≤ B*product w (R i) xs) :
    size a ≤ B * size (chosen a (play w R xs)) := by
  have eq : chosen a (play w R xs) = play w R xs a := by
    funext i
    apply Bool.eq_iff_iff.mpr
    rw [chosen,Bool.and_eq_true]
    exact ⟨And.right,fun h ↦ ⟨survives w R xs a h,h⟩⟩
  rw [eq]
  apply Nat.le_of_mul_le_mul_left _ (denom_pos w xs)
  have start : denom w xs * size a ≤ B * mass w R xs a := by
    rw [size,mass,Finset.mul_sum,Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    cases h : a i with
    | false => simp [bit]
    | true => simpa [bit] using large i h
  exact start.trans ((Nat.mul_le_mul_left B (play_mass w R xs a)).trans_eq (by ac_rfl))

abbrev Rules (m d : Nat) := Trace m → Gate d

def action (f : Rules m d) : Action m :=
  fun _ Y ↦ play w (f ∘ Y) (List.finRange d)

def Heavy (B : Nat) (G : Gate d) : Prop :=
  denom w (List.finRange d) ≤ B * product w G (List.finRange d)

def Compatible (F : Feature m q W) (k : Nat) (pool : Set (Trace m)) (f : Rules m d) : Prop :=
  ∀ x ∈ pool, ∀ y ∈ pool, (∀ c, ∃ b, f x c b = true ∧ f y c b = true) → edge F k x y = false

theorem good {F : Feature m q W} {pool : Set (Trace m)} {f : Rules m d}
    (large : ∀ x ∈ pool, Heavy w B (f x)) (safe : Compatible F k pool f) :
    Good F k B pool (action w f) := by
  constructor
  · exact fun _ Y a mem ↦ gain w (f ∘ Y) _ a (fun i yes ↦ large _ (mem i yes))
  intro n Y a mem i j li rj
  obtain ⟨hi,left⟩ := (Bool.and_eq_true ..).mp li
  obtain ⟨hj,right⟩ := (Bool.and_eq_true ..).mp rj
  exact safe _ (mem i hi) _ (mem j hj) (fun c ↦
    both w (f ∘ Y) c (List.finRange d) a left right (List.mem_finRange _))

theorem bit_le (G : Gate d) : goodBit w G c ≤ total w c := by
  unfold goodBit total
  have den (b : Bool) : w.weight c b * bit (G c b) ≤ w.weight c b := by
    cases G c b <;> simp [bit]
  exact Nat.add_le_add (den false) (den true)

theorem product_le (G : Gate d) : product w G xs ≤ denom w xs := by
  induction xs with
  | nil => exact le_rfl
  | cons i ys ih => exact Nat.mul_le_mul (bit_le w i G) ih

theorem denom_le {s : Nat} (short : ∀ i, total w i ≤ 2^s) :
    denom w xs ≤ 2^(s*xs.length) := by
  induction xs with
  | nil => simp [denom]
  | cons i ys ih =>
    rw [List.length_cons,Nat.mul_succ,Nat.pow_add,Nat.mul_comm _ (2^s)]
    exact Nat.mul_le_mul (short i) ih

theorem mass_bound {s : Nat} (short : ∀ i, total w i ≤ 2^s) :
    mass w R xs a < 2^(n+s*xs.length) := by
  have single (i : Fin n) : bit (a i) * product w (R i) xs ≤ 2^(s*xs.length) := by
    apply le_trans _ (denom_le w xs short)
    cases a i <;> simp [bit,product_le w xs (R i)]
  refine lt_of_le_of_lt (Finset.sum_le_sum fun i _ ↦ single i) ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,Nat.pow_add]
  exact Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (by positivity)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product
