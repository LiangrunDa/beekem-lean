module

public import Mathlib.Data.Fin.SuccPred

public import Proofs.BeeKEM.Security.SelectLevelsMixedAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Cover (touched)
open Neighborhood (Coord)
open Mixed (Seed encode Agrees)

abbrev Colors (q h : Nat) := Slot q → Fin h

def paints (s : Finset (Slot q)) (y : Colors q h) : Finset (Colors q h) :=
  univ.filter fun x ↦ ∀ j ∈ s, x j = y j

theorem paint_count (s : Finset (Slot q)) (y : Colors q h) :
    h^(q+1-s.card) ≤ (paints s y).card := by
  let X := {a // a ∉ s} → Fin h
  let build : X → Colors q h := fun r j ↦ if hj : j ∈ s then y j else r ⟨j,hj⟩
  have good (r : X) : build r ∈ paints s y :=
    mem_filter.mpr ⟨mem_univ _,fun j hj ↦ by simp [build,hj]⟩
  let f : X → ↥(paints s y) := fun r ↦ ⟨_,good r⟩
  have inj : Function.Injective f := by
    intro r t eq
    have e : build r = build t := congrArg Subtype.val eq
    funext j
    simpa only [build,dite_eq_right j.property] using congrFun e j.val
  simpa only [X,Fintype.card_coe,Fintype.card_fun,
    Fintype.card_subtype_compl (fun j ↦ j ∈ s),Slot,Fintype.card_fin] using
      Fintype.card_le_of_injective f inj

def colorCount (q h R : Nat) := h^R * ((h+1)*(q+1)+1)

def Covers {L : Nat} (R : Nat) (T : Fin L → Colors q h) :=
  ∀ s : Finset (Slot q), s.card ≤ R → ∀ y : Colors q h, ∃ u, ∀ j ∈ s, T u j = y j

theorem colors_exist (q : Nat) (hh : 0 < h) (R : Nat) :
    ∃ T : Fin (colorCount q h R) → Colors q h, Covers R T := by
  let _ : NeZero h := ⟨hh.ne'⟩
  let β := {p : Finset (Slot q) × Colors q h // p.1.card ≤ R}
  let S := fun p : β ↦ paints p.val.1 p.val.2
  have large (p : β) : Fintype.card (Colors q h) ≤ h^R * (S p).card := by
    have sz := (card_le_univ p.val.1).trans (Fintype.card_fin _).le
    refine le_trans ?_ (Nat.mul_le_mul (Nat.pow_le_pow_right hh p.property) (paint_count _ _))
    rw [← pow_add,Nat.add_sub_of_le sz]
    simp [Colors,Slot]
  have few : Fintype.card β < 2^((h+1)*(q+1)+1) := by
    have le : Fintype.card β ≤ Fintype.card (Finset (Slot q) × Colors q h) :=
      Fintype.card_le_of_injective Subtype.val Subtype.val_injective
    apply lt_of_le_of_lt le
    simp only [Fintype.card_prod,Fintype.card_finset,Colors,Fintype.card_fun,Slot,Fintype.card_fin]
    refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < 2) (Nat.lt_succ_self _))
    rw [Nat.succ_mul,add_comm (h*(q+1)),pow_add 2 (q+1),pow_mul]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
  obtain ⟨T,ok⟩ := Biased.hit_all S large (Nat.pow_pos hh) few
  refine ⟨T,fun s small y ↦ ?_⟩
  obtain ⟨u,mem⟩ := ok ⟨(s,y),small⟩
  exact ⟨u,(mem_filter.mp mem).2⟩

theorem colors_poly {q h R : Nat → Nat} (pq : PolyBound q) (ph : PolyBound h)
    (power : PolyBound (fun z ↦ h z ^ R z)) :
    PolyBound (fun z ↦ colorCount (q z) (h z) (R z)) :=
  let one := PolyBound.const 1
  power.mul (((ph.add one).mul (pq.add one)).add one)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Nearby
