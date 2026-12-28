module

public import Proofs.BeeKEM.Security.SelectLevelsReserveInitial

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} {d j k u v : Nat}

abbrev Plan (m q : Nat) := User m → Fin (q+2)

def ids (m : Nat) : List (User m) := List.ofFn id

theorem ids_len (m : Nat) : (ids m).length = m+1 := List.length_ofFn

theorem ids_mem (x : User m) : x ∈ ids m := List.mem_ofFn.mpr ⟨x,rfl⟩

def values (d : Plan m q) := fun x ↦ (d x).val

def plan (i : Slot q) (t : Transcript (User m)) : Plan m q :=
  fun x ↦ ⟨tip t.dag t.log (i.val+1) x,
    Nat.lt_succ_of_le (tip_le.trans (Nat.succ_le_of_lt i.isLt))⟩

theorem plan_eq (d : Plan m q) (i : Slot q) (t : Transcript (User m)) :
    plan i t = d ↔ tip t.dag t.log (i.val+1) = values d := by
  constructor
  · rintro rfl
    rfl
  intro eq
  exact funext fun x ↦ Fin.ext (congrFun eq x)

theorem plans (m q : Nat) : Fintype.card (Plan m q) = (q+2)^(m+1) := by
  simp [Plan,User]

def simulateOne (fill : P.SK) (d : Plan m q) (k : Nat) (i : Slot q)
    (A : Veil.Player (User m) P n) : Veil.Player (User m) P n :=
  preload (ids m) (fun l ↦ inner fill (values d) k i.val l A)

variable (fill : P.SK) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    {i : Target.Choice m q} {A : Veil.Player (User m) P n}

theorem one (d : Plan m q) (pos : 0 < k) (ok : Target.Before i A) :
    let G := (D.derived f).game
    let t := G.run A k w ω
    Game.Accept 1 true (G.run (simulateOne fill d k i.2.2.1 A) 1 w ω) ↔
      Screen.Accept k i.2.2.1.val t ∧ plan i.2.2.1 t = d := by
  dsimp only [simulateOne]
  rw [plan_eq]
  apply (preload_iff D f ω w (ids m) (fun l ↦ inner fill (values d) k i.2.2.1.val l A)).trans
  exact score fill _ D f k ω w pos ok fun x ↦
    List.mem_map_of_mem (List.mem_reverse.mpr (ids_mem x))

theorem unique (pos : 0 < k) (ok : Target.Before i A) :
    let G := (D.derived f).game
    Screen.Accept k i.2.2.1.val (G.run A k w ω) ↔
      ∃! d, Game.Accept 1 true (G.run (simulateOne fill d k i.2.2.1 A) 1 w ω) := by
  intro G
  let t := G.run A k w ω
  let d := plan i.2.2.1 t
  constructor
  · intro h
    refine ⟨d,(one fill D f k ω w d pos ok).mpr ⟨h,rfl⟩,?_⟩
    intro e he
    exact ((one fill D f k ω w e pos ok).mp he).2.symm
  rintro ⟨e,he,_⟩
  exact ((one fill D f k ω w e pos ok).mp he).1

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Reserve
