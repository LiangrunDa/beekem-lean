module

public import Proofs.BeeKEM.Security.LiveSelectiveRuns
public import Proofs.BeeKEM.Security.ResidualScore

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Public

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {U Ω : Type} {P : Suite} {n : Nat}

def Active (use : U → Nat → Prop) (v : Transcript U) : Prop :=
  ∃ u c i, use u c ∧ Query.challenge u c i ∈ v.log ∧ Query.update u i ∈ v.log

theorem Used.active {use : U → Nat → Prop} {v w : Transcript U}
    (h : Used use v w) : Active use v ∧ Active use w := by
  obtain ⟨u,c,i,on,v₁,v₂,w₁,w₂⟩ := h
  exact ⟨⟨u,c,i,on,v₁,v₂⟩,⟨u,c,i,on,w₁,w₂⟩⟩

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (B : Ω → Game.Player U (Controller.Reply n (Reply U P))) (k : Nat)
    (R : Ω → Transcript U → Prop) {use : Ω → U → Nat → Prop}

def selected (w : Nat → Bool) : Set (Coins Ω (Bits n)) :=
  {ω | R ω.1 (visible ((D.derived f).game.run (B ω.1) k w ω))}

theorem inactive_event (reads : ∀ x, Reads (use x) (B x)) (w v : Nat → Bool) :
    selected D f B k (fun x t ↦ R x t ∧ ¬Active (use x) t) w =
      selected D f B k (fun x t ↦ R x t ∧ ¬Active (use x) t) v := by
  ext ω
  let r := fun b ↦ visible ((D.derived f).game.run (B ω.1) k b ω)
  change (R ω.1 (r w) ∧ ¬Active (use ω.1) (r w)) ↔ (R ω.1 (r v) ∧ ¬Active (use ω.1) (r v))
  by_cases eq : r w = r v
  · rw [eq]
  obtain ⟨a,b⟩ := (derived_change D f k (reads ω.1) ω w v eq).active
  exact iff_of_false (fun h ↦ h.2 a) (fun h ↦ h.2 b)

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

theorem measurable_selected (w : Nat → Bool) : MeasurableSet (selected D f B k R w) := by
  apply FreshTape.sections
  intro x
  exact ((D.derived f).measurable_run (B x) k w (fun t ↦ R x (visible t))).preimage
    (measurable_const.prodMk measurable_id)

variable (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem split_selected (use : Ω → U → Nat → Prop) (w : Nat → Bool) :
    (law μ (uniform n)).real (selected D f B k R w) =
      (law μ (uniform n)).real (selected D f B k (fun x t ↦ R x t ∧ Active (use x) t) w) +
      (law μ (uniform n)).real (selected D f B k (fun x t ↦ R x t ∧ ¬Active (use x) t) w) := by
  have eq : selected D f B k R w =
      selected D f B k (fun x t ↦ R x t ∧ Active (use x) t) w ∪
      selected D f B k (fun x t ↦ R x t ∧ ¬Active (use x) t) w := by
    ext ω
    simp only [selected, Set.mem_union, Set.mem_ofPred_eq,← and_or_left,em,and_true]
  rw [eq]
  apply measureReal_union _ (measurable_selected ..)
  exact Set.disjoint_left.mpr fun _ a b ↦ b.2 a.2

theorem active_diff (reads : ∀ x, Reads (use x) (B x)) :
    diff (fun b ↦ (law μ (uniform n)).real (selected D f B k R (fun _ ↦ b))) =
    diff (fun b ↦ (law μ (uniform n)).real
      (selected D f B k (fun x t ↦ R x t ∧ Active (use x) t) (fun _ ↦ b))) := by
  rw [diff,diff,split_selected _ _ _ _ _ _ use,split_selected _ _ _ _ R _ use (fun _ ↦ false),
    inactive_event _ _ _ _ _ reads (fun _ ↦ true) (fun _ ↦ false),add_sub_add_right_eq_sub]

end Proofs.BeeKEM.Security.Live.Public
