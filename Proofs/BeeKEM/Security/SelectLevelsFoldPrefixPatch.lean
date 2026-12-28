module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixPair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Prefix

open Public (boundary)

variable {r u : Transcript (User m)} {b c : Nat}
    {xs ys : List (Query (User m))} {x : Query (User m)}

structure Patch (m q : Nat) where
  initial : User m → Bool
  words : ∀ j : Slot q, List (Word m (j.val+1))

namespace Patch

variable (D : Patch m q) (C : Policy m q)

structure Small (L : Nat) : Prop where
  size : ∀ j, (D.words j).length ≤ L
  valid : ∀ j, ∀ v ∈ D.words j, Fits q v

def change (t : Transcript (User m)) (j : Slot q) := lookup t (D.words j)

theorem flip_iff : (D.change t j).value = true ↔ word (j.val+1) t ∈ D.words j := lookup_iff

def apply : Policy m q where
  initial := D.initial
  rows t j := if (D.change t j).value then !(C.rows t j) else C.rows t j
  past j t r same := by
    have eq : (D.change t j).value = (D.change r j).value := by
      rw [Bool.eq_iff_iff,D.flip_iff,D.flip_iff,word_eq same]
    rw [eq,C.past j t r same]

theorem changed (t : Transcript (User m)) (j : Slot q) :
    (D.apply C).rows t j ≠ C.rows t j ↔ word (j.val+1) t ∈ D.words j := by
  rw [← D.flip_iff]
  simp only [apply]
  cases (D.change t j).value <;> cases C.rows t j <;> decide

def policy (i : Slot q) := lock i (D.apply C)

def emit (i : Slot q) (t : Transcript (User m)) (rows : Rows q) (j : Slot q) : Tick Bool :=
  let w := D.change t j
  let bit := if w.value then !(rows j) else rows j
  ⟨decide (j = i ∨ j < i ∧ bit = true),w.steps+12⟩

variable {C}

def reader (R : Reader C) (i : Slot q) : Reader (D.policy C i) where
  run t :=
    let r := R.run t
    let out := Cost.Path.table (D.emit i t r.value)
    ⟨out.value,r.steps+out.steps+(m+1)*4+4⟩
  correct t := by
    funext j
    simp only [Cost.Path.table_value,emit,R.correct,policy,lock]
    rw [Bool.eq_iff_iff,decide_eq_true_iff,decide_eq_true_iff]
    simp only [mem_filter,mem_univ,true_and]
    rfl

def fee (m q L p : Nat) := p + ((q+1)*(lookupFee q L+12+3)+2) + (m+1)*4+4

theorem steps {p : Nat} {R : Reader C} (small : D.Small L) (fast : R.Within p) (i : Slot q) :
    (D.reader R i).Within (fee m q L p) := by
  intro t len lim
  apply Nat.add_le_add_right _ 4
  apply Nat.add_le_add_right _ ((m+1)*4)
  apply Nat.add_le_add (fast t len lim)
  apply Cost.Path.table_steps
  intro j
  exact Nat.add_le_add_right (lookup_steps j.isLt (small.size j) len lim) 12

theorem fee_poly {m q L p : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pl : PolyBound L) (pp : PolyBound p) :
    PolyBound fun z ↦ fee (m z) (q z) (L z) (p z) :=
  let one := PolyBound.const 1
  let cell := ((lookup_poly pq pl).add (PolyBound.const 12)).add (PolyBound.const 3)
  let run := ((pq.add one).mul cell).add (PolyBound.const 2)
  ((pp.add run).add ((pm.add one).mul (PolyBound.const 4))).add (PolyBound.const 4)

end Patch

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
