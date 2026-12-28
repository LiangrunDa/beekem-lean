module

public import Proofs.BeeKEM.Security.SelectLevelsGrowBest

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound)
open Evidence (Allows Valid Stronger)
open TracePlan (Contains)

variable {E : Evidence m q h} {M N : Profile m q} {i j : Slot q} {k u d r : Nat}
    {t : Transcript (User m)} {hh : 0 < h}

open Cost.Path (table_value table_steps)

variable {F : Checks m q}

def first (F : Checks m q) (x : User m) : Tick Bool :=
  let ans := F (solo q x)
  ⟨ans.value,ans.steps + (m+q+8)⟩

def initial (F : Checks m q) : Tick (Profile m q) :=
  let tested := Cost.Path.table (first F)
  ⟨⟨tested.value,fun _ ↦ 0⟩,tested.steps + (q+5)⟩

theorem initial_value (ok : Reads E F) : (initial F).value = E.fill 0 := by
  have eq : (Cost.Path.table (first F)).value = E.initial := by
    rw [table_value]
    funext x
    exact Bool.eq_iff_iff.mpr ((ok (solo q x)).trans (solo_iff x))
  simp only [initial,eq,Evidence.fill]

def initialFee (m q u : Nat) := (m+1) * (u + (m+q+8) + 3) + 2 + (q+5)

theorem initial_steps (small : ∀ M, (F M).steps ≤ u) :
    (initial F).steps ≤ initialFee m q u := by
  have le (x : User m) : (first F x).steps ≤ u + (m+q+8) :=
    Nat.add_le_add_right (small _) _
  exact Nat.add_le_add_right (table_steps le) _

def fill (F : Checks m q) (h : Nat) : Nat → Tick (Profile m q)
  | 0 => initial F
  | n+1 =>
    let previous := fill F h n
    if lt : n < q+1 then
      let next := advance F previous.value ⟨n,lt⟩ h
      ⟨next.value,previous.steps + (next.steps + 3)⟩
    else ⟨previous.value,previous.steps + 3⟩

theorem fill_value (ok : Reads E F) (n : Nat) : (fill F h n).value = E.fill n := by
  induction n with
  | zero => exact initial_value ok
  | succ n ih =>
    simp only [fill,Evidence.fill]
    split
    next lt =>
      rw [ih]
      exact advance_value ok ⟨n,lt⟩
    exact ih

def fillFee (m q h u n : Nat) := initialFee m q u + n * (advanceFee q h u + 3)

theorem fill_steps (small : ∀ M, (F M).steps ≤ u) (h n : Nat) :
    (fill F h n).steps ≤ fillFee m q h u n := by
  unfold fillFee
  induction n with
  | zero => simpa only [fill,Nat.zero_mul,Nat.add_zero] using initial_steps small
  | succ n ih =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    simp only [fill]
    split
    · exact Nat.add_le_add ih (Nat.add_le_add_right (advance_steps small _ _ _) 3)
    exact Nat.add_le_add ih (Nat.le_add_left _ _)

theorem fill_poly {m q h u n : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pu : PolyBound u) (pn : PolyBound n) :
    PolyBound (fun z ↦ fillFee (m z) (q z) (h z) (u z) (n z)) :=
  let one := PolyBound.const 1
  let three := PolyBound.const 3
  let copy := pq.add (PolyBound.const 5)
  let soloCost := (pm.add pq).add (PolyBound.const 8)
  let start := (((pm.add one).mul ((pu.add soloCost).add three)).add (PolyBound.const 2)).add copy
  let step := (one.add (ph.mul ((pu.add copy).add (PolyBound.const 4)))).add copy
  start.add (pn.mul (step.add three))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Grow
