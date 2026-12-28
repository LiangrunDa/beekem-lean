module

public import Proofs.BeeKEM.Security.SelectLevelsSharePlayers

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Share

open Attention Concentration
open History (Tables Label region)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {C : References m q} {a b z k : Nat} {R U : Nat → Nat}
    {t : Transcript (User (m z))} {i : Tables m q z}
variable {G : Grouping m q} {u : Spot.Test m q} {F : Spot.Score m}

open Finset

theorem score_le {X I : Type} [Fintype I] {D : (X → Prop) → ℝ}
    (add : Spot.Additive D) (e : X → Prop) (f : X → I) :
    |D e| ≤ variation D e f := by
  let g := Fintype.equivFin I
  have first : D e = ∑ i, D (fun x ↦ e x ∧ f x = i) := by
    have eq := add.cells e (fun x ↦ g (f x)) univ
    simp only [mem_univ,and_true] at eq
    refine eq.trans (Fintype.sum_equiv g.symm _ _ fun j ↦ ?_)
    exact congrArg D (funext fun x ↦ propext
      (and_congr_right fun _ ↦ g.eq_symm_apply.symm))
  rw [first]
  exact abs_sum_le_sum_abs _ _

def minus (d : Target.Selectors m q) (p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ Spot.base d z k t ∧ ¬p z k t

theorem remove (add : ∀ z k, Spot.Additive (F z k))
    (small : WindowSmall q (total W d p G F))
    (sub : ∀ z k t, p z k t → Spot.base d z k t) :
    Residual.Close (fun z k ↦ F z (clipped q z k) (Spot.base d z (clipped q z k)))
      (fun z k ↦ F z (clipped q z k) (minus d p z (clipped q z k))) := by
  refine ((window_iff q _).mpr small).mono fun z k _ ↦ ?_
  let j := clipped q z k
  have eq : F z j (Spot.base d z j) - F z j (p z j) = F z j (minus d p z j) :=
    (add z j).remove (sub z j)
  change ENNReal.ofReal |F z j (Spot.base d z j) - F z j (minus d p z j)| ≤ _
  rw [← eq,sub_sub_cancel]
  exact ENNReal.ofReal_le_ofReal
    ((score_le (add z j) (p z j) (pair W d G z j)).trans (le_abs_self _))

theorem fixed_sub (d : Target.Selectors m q) (p : PublicEvent m) (z k t)
    (h : Spot.portion d p z k t) : Spot.base d z k t :=
  ⟨h.1.2.2.1,h.1.2.2.2.1⟩

def top (W : Law m) (d : Target.Selectors m q) (R : Nat → Nat) : PublicEvent m :=
  taken W d (fun _ _ _ ↦ True) R

theorem top_sub (W : Law m) (d : Target.Selectors m q) (R : Nat → Nat) (z k t)
    (h : top W d R z k t) : Spot.base d z k t :=
  fixed_sub d (fun _ _ _ ↦ True) z k t ⟨h.1.1,trivial⟩

theorem minus_top (W : Law m) (d : Target.Selectors m q) (R : Nat → Nat) :
    RealIff q (minus d (top W d R)) (plusLate d (tail W d R)) := by
  intro z k pos le t run
  let yes : PublicEvent m := fun z k ↦ History.common W (tag W d) (R z) z k
  have eq := Spot.actual_outside d yes z k pos le t run
  simpa only [Spot.outside,minus,top,taken,portion,high,Spot.unpaid,plusLate,tail,low,
    History.omitted,Spot.portion,exceptFor,yes,and_true] using eq

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
