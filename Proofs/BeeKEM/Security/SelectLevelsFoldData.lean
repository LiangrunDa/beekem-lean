module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignals

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Cuts

open Finset
open TracePlan (chosen required mem_chosen roster Ordered InitialClear ExtraClear)
open LeafChoice (blocked)
open Exposure (fee revealed)
open Common.Pack (Labeling)
open Neighborhood (Coord value)

variable {k L R r : Nat} {A : Finset (User m)} {J : Finset (Slot q)}

open Cost (Tick ViewBound)

structure Data (m q : Nat) where
  x : Finset (User m)
  y : Finset (User m)
  u : Finset (Slot q)
  v : Finset (Slot q)

def data (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m)) : Data m q :=
  ⟨initial hh i t,blocked k t,old hh i t,held k i t⟩

def gather {n : Nat} (f : Fin n → Tick Bool) : Tick (Finset (Fin n)) :=
  let a := Cost.Path.table f
  ⟨univ.filter (fun j ↦ a.value j = true),a.steps + 4*n + 2⟩

theorem gathered {n : Nat} (f : Fin n → Tick Bool) (j : Fin n) :
    j ∈ (gather f).value ↔ (f j).value = true := by
  simp [gather,Cost.Path.table_value]

def feeOf (n p : Nat) := n*(p+3) + 2 + 4*n + 2

theorem gather_steps {n p : Nat} {f : Fin n → Tick Bool} (bound : ∀ j, (f j).steps ≤ p) :
    (gather f).steps ≤ feeOf n p :=
  Nat.add_le_add_right (Nat.add_le_add_right (Cost.Path.table_steps bound) _) _

theorem feeOf_poly {n p : Nat → Nat} (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ feeOf (n z) (p z)) :=
  (((pn.mul (pp.add (PolyBound.const 3))).add (PolyBound.const 2)).add
    ((PolyBound.const 4).mul pn)).add (PolyBound.const 2)

variable (hh : 0 < h) (k : Nat) (i : Slot q) (t : Transcript (User m))

def read : Tick (Data m q) :=
  let X := gather (fun b : User m ↦ necessary hh i t (.inl b))
  let Y := gather (fun b : User m ↦ forbidden k t (Sum.inl (β := Slot q) b))
  let U := gather (fun j : Slot q ↦ necessary hh i t (.inr j))
  let V := gather (fun j : Slot q ↦ forbidden k t (.inr j))
  ⟨⟨X.value,Y.value,U.value.erase i,V.value.filter (· < i)⟩,
    X.steps + Y.steps + U.steps + V.steps + 8*(q+1) + 8⟩

theorem held_iff (j : Slot q) :
    j ∈ held k i t ↔ Sum.inr j ∈ revealed q k t ∧ j < i := by
  constructor
  · intro on
    obtain ⟨mem,bad⟩ := mem_inter.mp (mem_toRight.mp on)
    exact ⟨bad,Replay.Nearby.before mem⟩
  rintro ⟨bad,lt⟩
  exact (row_off lt).mpr (Exposure.revealed_iff.mp bad)

theorem read_eq (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t) :
    (read hh k i t).value = data hh k i t := by
  simp only [read,data,initial,old]
  congr 1
  · ext b
    rw [gathered,necessary_iff _ _ _ _ _ run hit,mem_toLeft]
  · ext b
    rw [gathered,forbidden_iff,Exposure.revealed_iff,LeafChoice.mem_blocked (q := q) (h := h)]
    rfl
  · ext j
    simp only [mem_erase,gathered,necessary_iff _ _ _ _ _ run hit,mem_toRight]
  · ext j
    rw [mem_filter,gathered,forbidden_iff,held_iff]

def readFee (m q h : Nat) :=
  feeOf (m+1) (needFee m q h) + feeOf (m+1) (forbidFee q) +
  feeOf (q+1) (needFee m q h) + feeOf (q+1) (forbidFee q) + 8*(q+1) + 8

theorem read_steps (len : t.log.length ≤ q+1) (views : ViewBound t.log (q+1)) :
    (read hh k i t).steps ≤ readFee m q h :=
  Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add
    (Nat.add_le_add (gather_steps (fun b ↦ necessary_steps hh i t (.inl b) len views))
      (gather_steps (fun b ↦ forbidden_steps k t (.inl b) len views)))
    (gather_steps (fun j ↦ necessary_steps hh i t (.inr j) len views)))
    (gather_steps (fun j ↦ forbidden_steps k t (.inr j) len views))) _) _

theorem read_poly {m q h : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) : PolyBound fun z ↦ readFee (m z) (q z) (h z) :=
  let s := pm.add (PolyBound.const 1)
  let n := pq.add (PolyBound.const 1)
  let a := need_poly pm pq ph
  let b := forbid_poly pq
  (((((feeOf_poly s a).add (feeOf_poly s b)).add (feeOf_poly n a)).add
    (feeOf_poly n b)).add ((PolyBound.const 8).mul n)).add (PolyBound.const 8)

end Cuts

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
