module

public import Proofs.BeeKEM.Security.SelectLevelsReplayShape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open HeaderLog
open Cost (Tick scanBound scan_poly every every_steps)

open Cost (divide divide_value divide_steps divideBound divide_poly)

variable (N : Network (User m) P)

def mergeFee (n : Nat) := n*(n+12)+5

theorem merge_mono {a b : Nat} (le : a ≤ b) : mergeFee a ≤ mergeFee b :=
  Nat.add_le_add_right (Nat.mul_le_mul le (Nat.add_le_add_right le _)) _

def buildTree (s : View) : Tick (Tree (User m) P) :=
  if hs : s.Nonempty then
    let cut := divide N.dag s
    let prior := buildTree cut.value.1
    let i := s.max' hs
    let msgs := cut.value.2.map N.msg
    let out := if s = N.dag.atEvent i then (N.msg i).apply prior.value
      else Batch.merge prior.value msgs
    ⟨out,prior.steps + (cut.steps + 6*s.card + mergeFee msgs.length + 7)⟩
  else ⟨.createGroup N.creator N.initial,3⟩
termination_by s.card
decreasing_by
  simp only [divide_value]
  exact Finset.card_lt_card (N.dag.prior_lt hs)

theorem buildTree_value (s : View) : (buildTree N s).value = N.materialize s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [buildTree,Network.materialize]
    by_cases hs : s.Nonempty
    · simp only [dite_eq_left hs,divide_value,ih _ (N.dag.prior_lt hs),Network.payload]
    simp only [dite_eq_right hs]

def batchFee (u : Nat) := divideBound u + 6*u + mergeFee u + 7

theorem buildTree_steps {u : Nat} (s : View) (cap : s.card ≤ u) :
    (buildTree N s).steps ≤ s.card * batchFee u + 3 := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rw [buildTree]
    by_cases hs : s.Nonempty
    · have lt := Finset.card_lt_card (N.dag.prior_lt hs)
      have prev := ih _ (N.dag.prior_lt hs) (lt.le.trans cap)
      have size := (Finset.card_le_card (N.dag.batch_sub s)).trans cap
      have total := Nat.mul_le_mul_right (batchFee u) lt
      rw [Nat.succ_mul] at total
      simp only [dite_eq_left hs,divide_value,List.length_map,Finset.length_sort]
      have fee := Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (divide_steps N.dag cap) (Nat.mul_le_mul_left 6 cap)) (merge_mono size)) 7
      unfold batchFee at *
      omega
    rw [dite_eq_right hs]
    exact Nat.le_add_left _ _

def treeFee (q : Nat) := (q+1)*batchFee (q+1)+3

theorem before_steps (i : Slot q) :
    (buildTree N (N.dag.past (i.val+1))).steps ≤ treeFee q := by
  have cap := Lottery.Audit.ancestors N.dag i
  exact (buildTree_steps N _ cap).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ cap) _)

theorem tree_poly {q : Nat → Nat} (pq : PolyBound q) :
    PolyBound (fun z ↦ treeFee (q z)) :=
  let u := pq.add (PolyBound.const 1)
  let merge := (u.mul (u.add (PolyBound.const 12))).add (PolyBound.const 5)
  let batch := (((divide_poly u).add ((PolyBound.const 6).mul u)).add merge).add (PolyBound.const 7)
  (u.mul batch).add (PolyBound.const 3)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay
