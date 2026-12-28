module

public import Proofs.BeeKEM.Security.SelectLevelsGrowAll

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

namespace FinalTests

open Agreement
open EndFilter (Test wrap scored)

variable {r : Nat → Nat} {d : Target.Selectors m q} {u : Spot.Test m q}
    {w : Nat → Nat} {z k : Nat}

open Spot (Score Additive variation flags byLabel testGroup_iff)

def Balanced (q : Nat → Nat) (F : Score m) (p : PublicEvent m) : Prop :=
  ∀ u : Spot.Test m q, WindowSmall q (fun z k ↦ F z k (portion p u z k))

variable {p : PublicEvent m} {G : Grouping m q} {F : Score m}

theorem Balanced.total (ok : Balanced q F p) :
    WindowSmall q (fun z k ↦ F z k (p z k)) := by
  simpa only [portion_all] using ok (Spot.always m q)

theorem Balanced.restrict (ok : Balanced q F p) (u : Spot.Test m q) :
    Balanced q F (portion p u) := by
  intro v
  have eq : portion (portion p u) v = portion p (both u v) := by
    funext z k t
    simp only [portion,both,Cost.Tick.both_true,and_assoc]
  rw [eq]
  exact ok _

theorem Balanced.grouped (ok : Balanced q F p) (add : ∀ z k, Additive (F z k))
    (d : Target.Selectors m q) (G : Grouping m q) :
    WindowSmall q (variation d p G F) := by
  let s := flags d p G F
  have small (b : Bool) : WindowSmall q
      (fun z k ↦ F z k (fun t ↦ p z k t ∧ s z k (Spot.label d G z k t) = b)) := by
    have eq : portion p (byLabel d (Spot.always m q) G s b) =
        fun z k t ↦ p z k t ∧ s z k (Spot.label d G z k t) = b := by
      funext z k t
      simp only [portion,byLabel,testGroup_iff,Spot.always,true_and]
    simpa only [eq] using ok (byLabel d (Spot.always m q) G s b)
  obtain ⟨a,sa,ha⟩ := small true
  obtain ⟨b,sb,hb⟩ := small false
  refine ⟨_,sa.add sb,fun z k pos le ↦ ?_⟩
  have eq : variation d p G F z k =
      F z k (fun t ↦ p z k t ∧ s z k (Spot.label d G z k t) = true) -
        F z k (fun t ↦ p z k t ∧ s z k (Spot.label d G z k t) = false) :=
    (add z k).variation (p z k) (Spot.label d G z k)
  rw [eq]
  exact (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (ha z k pos le) (hb z k pos le)))

def binary (u : Spot.Test m q) : Grouping m q where
  size _ := 2
  poly := PolyBound.const 2
  part z k _ t := if (u.run z k t).value then 1 else 0
  code z k :=
    ⟨fun _ t ↦ let a := u.run z k t
               ⟨if a.value then 1 else 0,a.steps + 2⟩,fun _ _ ↦ rfl⟩
  time := by
    obtain ⟨a,pa,ha⟩ := u.cheap
    exact ⟨_,pa.add (PolyBound.const 2),fun z k pos _ t len views ↦
      Nat.add_le_add_right (ha z k pos t len views) 2⟩

theorem balanced_iff (add : ∀ z k, Additive (F z k)) (d : Target.Selectors m q) :
    Balanced q F p ↔ ∀ G : Grouping m q, WindowSmall q (variation d p G F) := by
  refine ⟨fun ok ↦ ok.grouped add d,fun all u ↦ ?_⟩
  obtain ⟨a,sa,ha⟩ := all (binary u)
  refine ⟨a,sa,fun z k pos le ↦ le_trans ?_ (ha z k pos le)⟩
  have eq : F z k (portion p u z k) = Spot.component d p (binary u) F z k (1 : Fin 2) := by
    unfold Spot.component
    congr 1
    funext t
    cases b : (u.run z k t).value <;> simp [portion,Spot.label,binary,b]
  change ENNReal.ofReal |F z k (portion p u z k)| ≤ _
  rw [eq]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans ?_ (le_abs_self _)
  exact Finset.single_le_sum (f := fun j ↦ |Spot.component d p (binary u) F z k j|)
    (fun j _ ↦ abs_nonneg _) (Finset.mem_univ (1 : Fin 2))

end FinalTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
