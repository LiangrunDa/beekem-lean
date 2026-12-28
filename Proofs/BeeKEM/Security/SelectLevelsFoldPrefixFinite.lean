module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixRepair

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

variable {C : Policy m q} {X : Transcript (User m) → Prop}

theorem thin_iff : Thin hh k i C X L ↔
    ∀ j : Slot q, ∀ s : Nat, ∀ f : Fin s → Transcript (User m),
      (∀ u, X (f u) ∧ Wrong hh k i C j (f u)) →
      Function.Injective (fun u ↦ word (j.val+1) (f u)) → s ≤ L := by
  constructor
  · intro H j s f all inj
    apply Nat.cast_le (α := ENat) |>.mp
    apply le_trans _ (H j)
    exact (Set.le_encard_iff_exists_fin_injective _ s).mpr
      ⟨_,fun u ↦ ⟨f u,(all u).1,(all u).2,rfl⟩,inj⟩
  intro H j
  rw [← ENat.forall_natCast_le_iff_le]
  intro s le
  obtain ⟨g,mem,inj⟩ := (Set.le_encard_iff_exists_fin_injective _ _).mp le
  unfold mistakes at mem
  simp only [Set.mem_ofPred_eq] at mem
  choose f yes err same using mem
  apply Nat.cast_le.mpr
  apply H j s f (fun u ↦ ⟨yes u,err u⟩)
  intro u v eq
  exact inj ((same u).symm.trans (eq.trans (same v)))

def Repairs (hh : 0 < h) (k : Nat) (i : Slot q) (C : Policy m q)
    (X : Transcript (User m) → Prop) (L : Nat) :=
  ∃ D : Patch m q, D.Small L ∧ ∀ t, X t → Covers ((D.policy C i).atLog t) hh k i t

theorem one_finite (real : Real hh k i X) :
    Repairs hh k i C X L ↔ ∀ J : Finset (Subtype X), ∃ D : Patch m q, D.Small L ∧
      ∀ t ∈ J, Covers ((D.policy C i).atLog t.val) hh k i t.val := by
  classical
  constructor
  · rintro ⟨D,small,ok⟩ J
    exact ⟨D,small,fun t _ ↦ ok t.val t.property⟩
  intro localOK
  apply (patch_iff real).mpr
  constructor
  · intro r x t y
    obtain ⟨D,_,ok⟩ := localOK {⟨r,x⟩,⟨t,y⟩}
    exact of_correct (real r x).1 (real t y).1
      (correct_of (ok ⟨r,x⟩ (by simp))) (correct_of (ok ⟨t,y⟩ (by simp)))
  apply thin_iff.mpr
  intro j s f all inj
  let e : Fin s → Subtype X := fun u ↦ ⟨f u,(all u).1⟩
  obtain ⟨D,small,ok⟩ := localOK (univ.image e)
  have sub (u : Fin s) : word (j.val+1) (f u) ∈ (D.words j).toFinset := by
    have a := real _ (all u).1
    have c := (lock_iff a.1 a.2).mp (ok (e u) (mem_image_of_mem e (mem_univ _)))
    exact List.mem_toFinset.mpr (needed c (all u).2)
  have bound := card_le_card (show univ.image (fun u ↦ word (j.val+1) (f u)) ⊆
      (D.words j).toFinset from image_subset_iff.mpr fun u _ ↦ sub u)
  rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin] at bound
  exact bound.trans ((List.toFinset_card_le _).trans (small.size j))

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
