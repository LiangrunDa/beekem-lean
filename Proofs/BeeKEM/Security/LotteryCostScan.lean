module

public import Proofs.BeeKEM.Security.LotteryCostMatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open Cost (Tick ViewBound scanBound scan_poly collect_length)
open Meter.Log (allMarked allMarked_iff allMarkedBound allMarked_steps allMarked_poly)
open Neighborhood (Coord)

variable {m q N d p : Nat}

structure Scanner (s : Spots m q) where
  list : Slot q → Transcript (User m) → Tick (List (Coord m q))
  correct : ∀ i t, (list i t).value.toFinset = s i t

namespace Scanner

variable {s : Spots m q} (V : Scanner s)

def Within (p : Nat) : Prop :=
  ∀ i t, t.log.length ≤ q+1 → ViewBound t.log (q+1) →
    (V.list i t).steps ≤ p ∧ (V.list i t).value.length ≤ p

variable (d k : Nat) (i : Slot q) (tr : Transcript (User m))

def sizes : Tick Bool :=
  allMarked k tr fun a : Slot q ↦
    let xs := V.list a tr
    let n := tally xs.value
    ⟨decide (n.value ≤ d), xs.steps + n.steps + 2⟩

theorem sizes_value : (V.sizes d k tr).value = sparse d k s tr := by
  rw [Bool.eq_iff_iff, sizes, allMarked_iff, sparse_iff]
  simp only [tally, distinct_value, V.correct, decide_eq_true_eq]

def sizeBound (q p : Nat) := allMarkedBound q (p + tallyBound p + 2)

theorem sizes_steps (cost : V.Within p) (len : tr.log.length ≤ q+1)
    (views : ViewBound tr.log (q+1)) : (V.sizes d k tr).steps ≤ sizeBound q p := by
  apply allMarked_steps _ _ _ len views
  intro a
  obtain ⟨time, card⟩ := cost a tr len views
  exact Nat.add_le_add_right (Nat.add_le_add time (tally_steps _ card)) 2

def check (r : Fin (size m q d)) : Tick Bool :=
  let ids := V.list i tr
  let a := least tr.dag tr.log i
  let same := compareBits r a.value ids.value
  let ok := (allClear q k tr).both (V.sizes d k tr)
  ⟨ok.value && same.value, ids.steps + a.steps + same.steps + ok.steps + 5⟩

theorem check_value (r : Fin (size m q d)) :
    (V.check d k i tr r).value =
      ((clear q k tr && sparse d k s tr) &&
        CoveringArray.hit (s i tr) (Neighborhood.value (reference m q i tr)) (seedEquiv m q d r)) := by
  simp only [check, Tick.both, least_value, compareBits_value, V.correct, allClear_value,
    sizes_value, reference]

def checkBound (m q d p : Nat) :=
  p + leastBound m q (q+1) + compareBound p d + (allClearBound m q + sizeBound q p + 1) + 5

theorem check_steps (r : Fin (size m q d)) (cost : V.Within p) (len : tr.log.length ≤ q+1)
    (views : ViewBound tr.log (q+1)) : (V.check d k i tr r).steps ≤ checkBound m q d p := by
  obtain ⟨time, card⟩ := cost i tr len views
  apply Nat.add_le_add_right _ 5
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.add_le_add time (least_steps tr.dag tr.log i len views))
      (compareBits_steps r _ _ card)
  · exact Nat.add_le_add_right
      (Nat.add_le_add (allClear_steps k q tr len views) (V.sizes_steps d k tr cost len views)) 1

def program : Program (draw d k (clear q k) s (reference m q)) where
  build := fun a r ↦ build a r
  test := fun a r t ↦ V.check d k a t r
  build_value := fun _ _ ↦ build_value _ _
  test_value := fun _ _ _ ↦ V.check_value _ _ _ _ _

def bound (m q d p : Nat) := buildBound m q + checkBound m q d p

theorem bounded (cost : V.Within p) :
    (V.program d k).Within (bound m q d p) where
  build := fun _ _ ↦ (build_steps _ _).trans (Nat.le_add_right _ _)
  test := fun j r t len views ↦ (V.check_steps d k j t r cost len views).trans (Nat.le_add_left _ _)

theorem bound_poly {m q d p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pd : PolyBound d) (pp : PolyBound p) :
    PolyBound (fun z ↦ bound (m z) (q z) (d z) (p z)) :=
  let one := PolyBound.const 1
  let sizes := allMarked_poly pq ((pp.add (tally_poly pp)).add (PolyBound.const 2))
  let pass := ((allClear_poly pm pq).add sizes).add one
  let mask := least_poly pm pq (pq.add one)
  let total := (((pp.add mask).add (compare_poly pp pd)).add pass).add (PolyBound.const 5)
  (build_poly pm pq).add total

end Scanner

def plainScanner (m q : Nat) : Scanner (places m q) where
  list i t := inspect i t.log
  correct i t := by simp only [inspect_value, places, Cover.touched]

def plainBound (q : Nat) := scanBound (q+1) 10 + (q+1)

theorem plain_steps : (plainScanner m q).Within (plainBound q) := by
  intro i t len _
  exact ⟨(inspect_steps i t.log len).trans (Nat.le_add_right _ _),
    ((collect_length _ _).trans len).trans (Nat.le_add_left _ _)⟩

theorem plain_poly {q : Nat → Nat} (pq : PolyBound q) : PolyBound (fun z ↦ plainBound (q z)) :=
  let n := pq.add (PolyBound.const 1)
  (scan_poly n (PolyBound.const 10)).add n

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
