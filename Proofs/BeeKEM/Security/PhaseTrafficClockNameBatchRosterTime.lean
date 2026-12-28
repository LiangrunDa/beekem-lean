module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameBatchRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

namespace Batch

namespace Order

open Polar.Stagger (author)

variable {m q : Nat} {xs : List (Query (User m))}

def count (x : User m) : List (Query (User m)) → Tick Nat
  | [] => ⟨1,1⟩
  | a :: xs =>
    let z := count x xs
    match entry a with
    | none => ⟨z.value,z.steps+5⟩
    | some y => ⟨if x = y then 1 else z.value+1,z.steps+9⟩

theorem count_value (x : User m) (xs : List (Query (User m))) :
    (count x xs).value = rank x xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [count,rank]
    cases entry a <;> simp only [ih]

theorem count_steps (x : User m) (xs : List (Query (User m))) :
    (count x xs).steps ≤ 9*xs.length+1 := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    rw [count,List.length_cons]
    cases entry a <;> dsimp only <;> omega

def divides (d : Nat) : Nat → Nat → Tick Bool
  | 0, n => ⟨decide (n = 0),2⟩
  | b+1, n =>
    if n < d then ⟨decide (n = 0),4⟩ else
      let z := divides d b (n-d)
      ⟨z.value,z.steps+5⟩

theorem divides_true {d b n : Nat} (pos : 0 < d) (short : n ≤ b) :
    (divides d b n).value = true ↔ d ∣ n := by
  induction b generalizing n with
  | zero =>
    have h : n = 0 := by omega
    simp [divides,h]
  | succ b ih =>
    rw [divides]
    split
    · rename_i small
      simp only [decide_eq_true_eq]
      exact ⟨fun h ↦ h.symm ▸ dvd_zero d,
        fun h ↦ Nat.eq_zero_of_not_pos fun pos ↦ small.not_ge (Nat.le_of_dvd pos h)⟩
    rename_i large
    dsimp only
    rw [ih (n := n-d) (by omega)]
    exact Nat.dvd_sub_iff_left (Nat.le_of_not_gt large) (Nat.dvd_refl d)

theorem divides_steps (d b n : Nat) : (divides d b n).steps ≤ 5*b+2 := by
  induction b generalizing n with
  | zero => exact le_rfl
  | succ b ih =>
    rw [divides]
    specialize ih (n-d)
    split <;> dsimp only <;> omega

def compute (xs : List (Query (User m))) : Tick (Fin 2) :=
  let z := Feature.splitLast xs
  match author z.value.2 with
  | none => ⟨0,z.steps+3⟩
  | some x =>
    let a := count x xs
    let b := tally x xs
    let v := divides a.value b.value b.value
    ⟨if v.value then 1 else 0,z.steps+a.steps+b.steps+v.steps+7⟩

theorem compute_value (i : Wide.Slot q) (xs : List (Query (User m))) :
    (compute xs).value = (bit m q).get i xs := by
  simp only [compute,Feature.splitLast_value,bit]
  cases author xs.getLast? with
  | none => rfl
  | some x =>
    simp only [count_value,tally_value,divides_true (rank_pos xs x) le_rfl]

def time (q : Nat) := 27*(q+1)+13

def program (m q : Nat) : Feature.Program (bit m q) :=
  ⟨fun _ xs ↦ compute xs,compute_value⟩

theorem bound (m q : Nat) : (program m q).Within (time q) := by
  intro i xs len _
  have last := Feature.splitLast_steps xs
  simp only [time,program,compute]
  split
  · dsimp only
    omega
  rename_i x _
  have a := count_steps x xs
  have b := tally_steps x xs
  have c := divides_steps (count x xs).value (tally x xs).value (tally x xs).value
  have t : (tally x xs).value ≤ xs.length := by
    rw [tally_value,tick]
    exact List.countP_le_length
  dsimp only
  omega

section Family

open Learning.Joint (outputs)
open Filtered.Selective (Tiny)
open Phase.Auto (Cuts)
open Oracle.RandomBits (SameTraining)

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

def flags (m q : Nat → Nat) : Flags m q := fun z _ ↦ bit (m z) (q z)

def programs (m q : Nat → Nat) : Codes (flags m q) :=
  fun z _ ↦ ⟨program (m z) (q z),1⟩

theorem steady : Steady (flags m q) := fun _ _ _ ↦ stable

theorem timely (m : Nat → Nat) (pq : PolyBound q) : Fast (programs m q) := by
  refine ⟨PolyBound.const 2,fun z ↦ time (q z),?_,?_⟩
  · exact ((PolyBound.const 27).mul (pq.add (PolyBound.const 1))).add (PolyBound.const 13)
  intro z k _
  exact ⟨show 1 ≤ 27*(q z+1)+13 by omega,bound _ _⟩

def table (m q : Nat → Nat) := codes (programs m q)

theorem quick (pm : PolyBound m) (pq : PolyBound q) : Fast (table m q) :=
  fast pm pq (timely m pq)

theorem unchanged : Steady (fields (flags m q)) := Batch.steady steady

open MeasureTheory
open Lottery.Retry (mean_const)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

theorem rounds
    (h : Session hh K e S f A (fun z _ t ↦ Rounds (q z) t)) :
    PublicBatches (flags m q) hh K e S f A := by
  intro z k lo hi
  refine (h z k lo hi).mono ?_
  intro x good y D t win
  exact (good y win).delivered
    (Truth.derived D (f z) (A z (Derived.tags x)) k (fun _ ↦ false) (x,y))

theorem meets
    (h : Session hh K e S f A (fun z _ t ↦ Rounds (q z) t)) :
    Names.Almost (fields (flags m q)) hh K e S f A 0 :=
  (rounds h).almost

end Family

end Order

end Batch

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
