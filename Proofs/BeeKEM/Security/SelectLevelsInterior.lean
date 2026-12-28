module

public import Proofs.BeeKEM.Security.SelectLevelsTimeline

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Phase.Private.Single

def Interior (d : Target.Choice m q) : Prop :=
  0 < m ∧ 0 < d.2.2.1.val ∧ d.2.2.1.val + 3 ≤ q ∧ Timeline.Ordered d

theorem Interior.four {d : Target.Choice m q} (yes : Interior d) : 4 ≤ q :=
  (Nat.add_le_add_right yes.2.1 3).trans yes.2.2.1

namespace Groups

def outer (m h : Nat) (i : Slot q) : Groups m q 1 :=
  ⟨fun _ _ ↦ 0,fun _ ↦ if m = 0 ∨ i.val = 0 then Profile.only m h i else Profile.through m h i⟩

theorem outer_deep (m h : Nat) (i : Slot q) (r : Fin 1) :
    h ≤ ((outer m h i).profile r).keep i := by
  simp only [outer]
  split <;> simp [Profile.only,Profile.through]

variable {L : Nat} {G : Groups m q L} {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n}
    {f : Transform (Draw P m q h) n} {k : Nat} {A : Derived.Tagged P n m q}
    {i : Slot q} {d : Target.Choice m q}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable {S : Sources P Unit}
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)

theorem Covers.null_defect (cover : G.Covers hh K e f k A i S) (b : Bool) :
    law (draws S m q h) (uniform n) (G.defect hh K e f k A i b) = 0 := by
  let X := {x : Draw P m q h | ¬ ∀ y, let t := transcript hh K e f k A x y
    Screen.Accept k i.val t →
      (Evidence.observe k t (HeaderLog.equalities (table x))).Valid (G.profile (G.part i t))}
  have null : draws S m q h X = 0 := ae_iff.mp cover.2
  have sub : G.defect hh K e f k A i b ⊆ X ×ˢ Set.univ := by
    rintro ⟨x,y⟩ ⟨hit,no⟩
    refine ⟨fun ok ↦ no ?_,Set.mem_univ _⟩
    obtain ⟨v,eq,_⟩ := Screen.simulate (fun _ ↦ true) (generate m q h hh K e) f k
      (A (Derived.tags x)) x (ReadTree.cut (FlexEnd.At.cut i b) y)
    have view : outcome hh K e f k A i b (x,y) = transcript hh K e f k A x v := eq
    change Screen.Accept k i.val (outcome hh K e f k A i b (x,y)) at hit
    rw [view] at hit
    have valid := ok v hit
    dsimp only at valid
    rw [← view] at valid
    exact valid
  exact measure_mono_null sub (by rw [law,Measure.prod_prod,null,zero_mul])

include limit room

theorem Covers.no_omission (cover : G.Covers hh K e f k A i S) (b : Bool) :
    G.missedRate hh K e f k A i S b = 0 := by
  have null := measure_mono_null (missed_subset limit room b) (cover.null_defect b)
  rw [missedRate,measureReal_def,null,ENNReal.toReal_zero]

theorem outer_covers (before : ∀ tags, Target.Before d (A tags)) (out : ¬ Interior d) :
    (outer m h d.2.2.1).Covers hh K e f k A d.2.2.1 S := by
  by_cases single : m = 0 ∨ d.2.2.1.val = 0
  · simp only [outer,ite_eq_left single]
    rcases single with zero|first
    · exact single_zero zero limit room
    exact first_row limit room first
  simp only [outer,ite_eq_right single]
  by_cases late : q ≤ d.2.2.1.val + 2
  · exact late_row limit room late
  apply prefix_of_received limit room
  apply ae_of_all
  intro x y t hit
  obtain ⟨u,c,ask⟩ := hit.2.1
  have early := Timeline.ordered ((generate m q h hh K e).derived f).game k (x,y)
    (fun _ ↦ false) (before (Derived.tags x)) ask
  exact (out ⟨Nat.pos_of_ne_zero (not_or.mp single).1,Nat.pos_of_ne_zero (not_or.mp single).2,
    Nat.lt_of_not_ge late,early⟩).elim

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
