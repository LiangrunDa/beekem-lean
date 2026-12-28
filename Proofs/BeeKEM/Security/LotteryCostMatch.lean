module

public import Proofs.BeeKEM.Security.LotteryCostWallet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open Cost (Tick collect collect_value collect_length collect_steps every every_true every_steps
  scanBound scan_poly scan_mono)
open Cost.Path (table_value table_steps)
open Meter.Log (testAll testAll_value testAll_steps testBound test_poly fillBound fill_poly)
open Neighborhood (Coord value)
open CoveringArray (hit Agrees padded pattern)

variable {α : Type} {m q N d : Nat}

def distinct [DecidableEq α] : List α → Tick (Finset α)
  | [] => ⟨∅, 1⟩
  | x :: xs =>
    let r := distinct xs
    ⟨insert x r.value, r.steps + 4*r.value.card + 3⟩

theorem distinct_value [DecidableEq α] (xs : List α) :
    (distinct xs).value = xs.toFinset := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp only [distinct, ih, List.toFinset_cons]

theorem distinct_steps [DecidableEq α] (xs : List α) (len : xs.length ≤ N) :
    (distinct xs).steps ≤ scanBound xs.length (4*N+2) := by
  induction xs with
  | nil => simp [distinct, scanBound]
  | cons x xs ih =>
    have old := ih (by simpa using le_trans (Nat.le_succ xs.length) len)
    have cap := List.toFinset_card_le (l := xs)
    simp only [distinct, distinct_value, scanBound, List.length_cons, Nat.succ_mul] at len old ⊢
    omega

variable (i : Slot q) (qs : List (Query (User m))) (r : Fin (size m q d)) (a : Mask m q)

def inspect : Tick (List (Coord m q)) :=
  collect (fun x ↦ ⟨Cover.entry i x, 10⟩) qs

theorem inspect_value : (inspect i qs).value = qs.filterMap (Cover.entry i) :=
  collect_value _ _

theorem inspect_steps (len : qs.length ≤ N) :
    (inspect i qs).steps ≤ scanBound N 10 :=
  collect_steps len fun _ _ ↦ le_rfl

def tally (xs : List (Coord m q)) : Tick Nat :=
  let s := distinct xs
  ⟨s.value.card, s.steps + s.value.card + 1⟩

theorem tally_value : (tally (inspect i qs).value).value = (Cover.touched i qs).card := by
  simp only [tally, distinct_value, inspect_value, Cover.touched]

def tallyBound (N : Nat) := scanBound N (4*N+2) + N + 1

theorem tally_steps (xs : List (Coord m q)) (len : xs.length ≤ N) :
    (tally xs).steps ≤ tallyBound N := by
  simp only [tally, distinct_value]
  exact Nat.add_le_add_right (Nat.add_le_add
    ((distinct_steps xs len).trans (scan_mono len le_rfl)) ((List.toFinset_card_le xs).trans len)) 1

def shortList (d : Nat) : Tick Bool :=
  let raw := inspect i qs
  let n := tally raw.value
  ⟨decide (n.value ≤ d), raw.steps + n.steps + 2⟩

theorem shortList_iff :
    (shortList i qs d).value = true ↔ (Cover.touched i qs).card ≤ d := by
  simp only [shortList, tally_value, decide_eq_true_eq]

def shortBound (N : Nat) := scanBound N 10 + tallyBound N + 2

theorem shortList_steps (len : qs.length ≤ N) :
    (shortList i qs d).steps ≤ shortBound N :=
  Nat.add_le_add_right (Nat.add_le_add (inspect_steps i qs len)
    (tally_steps _ ((collect_length _ _).trans len))) 2

def tail (r : Fin (size m q d)) (n : Nat) : Tick Bool :=
  testAll (d-n) fun j ↦
    ⟨decide (seedEquiv m q d r (.inr (Fin.castLE (Nat.sub_le _ _) j)) = false), 10⟩

theorem tail_steps (n : Nat) : (tail r n).steps ≤ testBound d 10 := by
  unfold tail
  refine (testAll_steps (p := 10) (fun _ ↦ le_rfl)).trans ?_
  apply Nat.add_le_add_right _ 1
  exact Nat.add_le_add (scan_mono (Nat.sub_le _ _) le_rfl)
    (Nat.mul_le_mul_left 3 (Nat.sub_le _ _))

def compareBits (xs : List (Coord m q)) : Tick Bool :=
  let n := tally xs
  let seed := seedEquiv m q d r
  let left := every xs fun c ↦ ⟨decide (seed (.inl c) = value a c), 12⟩
  let rest := tail r n.value
  ⟨left.value && rest.value, n.steps + left.steps + rest.steps + 4⟩

theorem compareBits_value (xs : List (Coord m q)) :
    (compareBits r a xs).value = hit xs.toFinset (value a) (seedEquiv m q d r) := by
  rw [Bool.eq_iff_iff, hit, decide_eq_true_eq]
  have nc : (tally xs).value = xs.toFinset.card := by simp only [tally, distinct_value]
  simp only [compareBits, nc]
  simp only [tail, testAll_value, Bool.and_eq_true, every_true, List.all_eq_true,
    List.mem_finRange, true_implies, decide_eq_true_eq, Agrees, padded]
  constructor
  · rintro ⟨left,right⟩ c mem
    rcases Finset.mem_union.mp mem with old | rest
    · obtain ⟨x,h,rfl⟩ := Finset.mem_image.mp old
      exact left x (List.mem_toFinset.mp h)
    · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp rest
      exact right j
  · intro eq
    refine ⟨fun c mem ↦ eq (.inl c) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
      (List.mem_toFinset.mpr mem))), ?_⟩
    intro j
    exact eq (.inr (Fin.castLE (Nat.sub_le _ _) j))
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

def compareBound (N d : Nat) :=
  tallyBound N + scanBound N 12 + testBound d 10 + 4

theorem compareBits_steps (xs : List (Coord m q)) (len : xs.length ≤ N) :
    (compareBits r a xs).steps ≤ compareBound N d := by
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add _ (tail_steps r _)
  apply Nat.add_le_add (tally_steps xs len)
  exact every_steps len fun _ _ ↦ le_rfl

def build : Tick (Mask m q) :=
  let mask := Cover.mask i (fun a ↦ seedEquiv m q d r (.inl a))
  let init := Cost.Path.table fun x ↦ ⟨mask.initial x, 8⟩
  let rows := Cost.Path.table fun j ↦ ⟨mask.row j, 12⟩
  ⟨⟨init.value, rows.value⟩, init.steps + rows.steps + 2⟩

theorem build_value :
    (build i r).value = Cover.mask i (fun a ↦ seedEquiv m q d r (.inl a)) := by
  simp only [build, table_value]

def buildBound (m q : Nat) := fillBound (m+1) 8 + fillBound (q+1) 12 + 2

theorem build_steps : (build i r).steps ≤ buildBound m q := by
  apply Nat.add_le_add_right _ 2
  apply Nat.add_le_add
  · exact table_steps fun _ ↦ le_rfl
  · exact table_steps fun _ ↦ le_rfl

theorem tally_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ tallyBound (N z)) :=
  ((scan_poly pn (((PolyBound.const 4).mul pn).add (PolyBound.const 2))).add pn).add
    (PolyBound.const 1)

theorem short_poly {N : Nat → Nat} (pn : PolyBound N) :
    PolyBound (fun z ↦ shortBound (N z)) :=
  ((scan_poly pn (PolyBound.const 10)).add (tally_poly pn)).add (PolyBound.const 2)

theorem compare_poly {N d : Nat → Nat} (pn : PolyBound N) (pd : PolyBound d) :
    PolyBound (fun z ↦ compareBound (N z) (d z)) :=
  let n := tally_poly pn
  ((n.add (scan_poly pn (PolyBound.const 12))).add (test_poly pd (PolyBound.const 10))).add
    (PolyBound.const 4)

theorem build_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ buildBound (m z) (q z)) :=
  let one := PolyBound.const 1
  ((fill_poly (pm.add one) (PolyBound.const 8)).add (fill_poly (pq.add one)
    (PolyBound.const 12))).add (PolyBound.const 2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
