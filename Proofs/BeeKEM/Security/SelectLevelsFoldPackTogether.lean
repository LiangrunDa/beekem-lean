module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackGroups

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Levels.Online.Adaptive.Ordinal (Guess Chart)
open TracePlan (Ordered InitialClear ExtraClear roster)

open Adaptive.Greedy (Repeats)
open Adaptive.Ordinal (seed loss costAt)

namespace Pack

variable {d : Target.Selectors m q} {p : PublicEvent m}

theorem same_class {b n k : Nat} {i : Slot n} {x t : Transcript (User b)}
    (need : (roster i t).toLeft ⊆ (roster i x).toLeft)
    (safe : Disjoint (roster i x).toLeft (LeafChoice.blocked k t))
    (ranks : ∀ y, Turns.atSlot x i y = Turns.atSlot t i y) :
    costAt k i x t = 0 := by
  have zero : Adaptive.Ordinal.differences i x t = ∅ := by
    simp [Adaptive.Ordinal.differences,ranks]
  rw [Adaptive.Ordinal.costAt,Adaptive.Ordinal.mistakes,Finset.sdiff_eq_empty_iff_subset.mpr need,
    Finset.disjoint_iff_inter_eq_empty.mp safe,zero]
  simp

theorem homogeneous
    (clean : ∀ z k t, relevant d p z k t → Ordered (d z).2.2.1 t ∧ InitialClear k (d z).2.2.1 t)
    (tag : ∀ z, Nat → Transcript (User (m z)) → Fin (L z) → Prop)
    (all : ∀ z k t, relevant d p z k t → ∃ w, tag z k t w)
    (same : ∀ z k x t w, relevant d p z k x → relevant d p z k t →
      tag z k x w → tag z k t w →
      (roster (d z).2.2.1 x).toLeft = (roster (d z).2.2.1 t).toLeft ∧
      ∀ y, Turns.atSlot x (d z).2.2.1 y = Turns.atSlot t (d z).2.2.1 y) : Pack d p L 0 0 := by
  apply grouped clean tag all
  intro z k x t w hx ht left right
  obtain ⟨eq,ranks⟩ := same z k x t w hx ht left right
  have safe : Disjoint (roster (d z).2.2.1 x).toLeft (LeafChoice.blocked k t) := by
    rw [eq]
    exact (clean z k t ht).2
  exact .inl (same_class eq.ge safe ranks).le

def together (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  let i := (d z).2.2.1
  Screen.Accept k i.val t → Ordered i t ∧ (roster i t).toLeft = ∅ ∧
    ∀ x y, Turns.atSlot t i x = Turns.atSlot t i y

theorem uniform (d : Target.Selectors m q) :
    Pack d (together d) (fun z ↦ q z+2) 0 0 := by
  refine homogeneous (fun z k t h ↦ ?_)
    (fun z _ t w ↦ ∀ b, Turns.atSlot t (d z).2.2.1 b = w.val) ?_ ?_
  · have ok := h.2.2.2.1 h.2.2.2.2
    exact ⟨ok.1,by simp only [InitialClear,ok.2.1,Finset.disjoint_empty_left]⟩
  · intro z k t h
    have ok := h.2.2.2.1 h.2.2.2.2
    exact ⟨⟨_,Nat.lt_succ_of_le (Adaptive.Ordinal.target_le h.2.2.1 h.2.2.2.2 0)⟩,
      fun b ↦ ok.2.2 b 0⟩
  intro z k x t w hx ht left right
  exact ⟨(hx.2.2.2.1 hx.2.2.2.2).2.1.trans (ht.2.2.2.1 ht.2.2.2.2).2.1.symm,
    fun b ↦ (left b).trans (right b).symm⟩

end Pack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
