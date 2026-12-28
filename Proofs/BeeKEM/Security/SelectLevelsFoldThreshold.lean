module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRule

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded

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

namespace Threshold

open Varying (height poly_height)
open Registration
open Cuts (Full price)

variable (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q) (u : Spot.Test m q)

noncomputable def masks (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (d : Target.Selectors m q) : Masks m q where
  size z := Cuts.count (m z) (q z) (L z) (L z)
  poly := Cuts.count_poly pm pq pl pl
  entry z _ := Cuts.book (d z).2.2.1 (L z) (L z)

def light (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Full (Varying.positive q z) k (d z).2.2.1 t ∧ price (Varying.positive q z) k (d z).2.2.1 t ≤ L z

def safe (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t → light d L z k t

def piece (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ (u.run z k t).value = true ∧ light d L z k t

def low (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ light d L z k t

def rest (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ ¬ light d L z k t

theorem adequate : (masks pm pq pl d).Adequate d (safe d L) := by
  intro z k _ _ t run hit ok
  obtain ⟨full,cheap⟩ := ok hit
  exact Cuts.of_price run hit full cheap

def filter (pm : PolyBound m) (pq : PolyBound q) (L : Nat → Nat)
    (d : Target.Selectors m q) (u : Spot.Test m q) : Spot.Test m q where
  run z k t := (u.run z k t).both <|
    Cuts.gate (Varying.positive q z) k (d z).2.2.1 (Cuts.Rule.under _ _ (L z)) t
  cheap := by
    obtain ⟨w,pw,fee⟩ := u.cheap
    refine ⟨_,(pw.add (Cuts.gate_poly pm pq (poly_height pq))).add (PolyBound.const 1),?_⟩
    intro z k pos t len views
    exact Nat.add_le_add_right (Nat.add_le_add (fee z k pos t len views)
      (Cuts.gate_steps _ _ _ _ _ len views)) 1

noncomputable def directory :=
  (masks pm pq pl d).directory d (filter pm pq L d u) pm pq

theorem realizes : (directory pm pq pl d u).Realizes d (piece d u L) := by
  intro z k pos le
  obtain ⟨sound,unique,eq⟩ := (masks pm pq pl d).realizes d (filter pm pq L d u) pm pq z k pos le
  refine ⟨sound,unique,fun t run ↦ Iff.trans ?_ (eq t run)⟩
  simp only [piece,Masks.selected,filter,Cost.Tick.both_true]
  apply and_congr_right
  intro hit
  rw [Cuts.under_iff run hit]
  exact ⟨fun yes ↦ ⟨⟨yes.1,yes.2⟩,Cuts.of_price run hit yes.2.1 yes.2.2⟩,fun yes ↦ yes.1⟩

theorem realizes_low : (directory pm pq pl d (Spot.always m q)).Realizes d (low d L) := by
  have eq : piece d (Spot.always m q) L = low d L := by
    funext z k t
    simp [piece,Spot.always,low]
  rw [← eq]
  exact realizes pm pq pl d _

end Threshold

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Folded
