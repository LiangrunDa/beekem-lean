module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoReach

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Chrono

open IdealSecret SingleChallenge Wide Wide.Select Wide.Select.Timing
open Wide.Select.Common.Pack
open Neighborhood (Coord value)
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune

variable {m q k d W n L : Nat} {i j a b : Wide.Slot q} {x : User m}
    {s : View} {t v : Trace m} {c : Coord m q}

variable {lo hi l r : Nat}

def span (m q lo hi : Nat) : Range m q :=
  if h : lo ≤ last m q then
    (⟨lo,Nat.lt_succ_of_le h⟩,⟨min hi (last m q),Nat.lt_succ_of_le (min_le_right _ _)⟩)
  else (0,0)

theorem span_contains (c : Coord m q) (lo hi : Nat) :
    (span m q lo hi).1.val ≤ address c ∧ address c ≤ (span m q lo hi).2.val ↔
      lo ≤ address c ∧ address c ≤ hi := by
  unfold span
  split
  · simp only [le_min_iff,address_le,and_true]
  simp only [Fin.val_zero]
  have := address_pos c
  have := address_le c
  omega

def skip (m l r : Nat) (x : User m) : Bool :=
  decide (x.val < l ∨ r < x.val)

def pages (m q l r lo hi : Nat) : Spans m q 3 := fun i ↦
  if i.val = 0 then span m q 1 (min l (m+1))
  else if i.val = 1 then span m q (r+2) (m+1)
  else span m q (m+1+max lo 1) (m+1+hi)

theorem in_pages (c : Coord m q) (l r lo hi : Nat) :
    marked (pages m q l r lo hi) c = true ↔
      (1 ≤ address c ∧ address c ≤ min l (m+1)) ∨
      (r+2 ≤ address c ∧ address c ≤ m+1) ∨
      (m+1+max lo 1 ≤ address c ∧ address c ≤ m+1+hi) := by
  rw [marked_iff]
  constructor
  · rintro ⟨i,h⟩
    by_cases left : i.val = 0
    · rw [pages,ite_eq_left left,span_contains] at h
      exact .inl h
    by_cases mid : i.val = 1
    · rw [pages,ite_eq_right left,ite_eq_left mid,span_contains] at h
      exact .inr (.inl h)
    rw [pages,ite_eq_right left,ite_eq_right mid,span_contains] at h
    exact .inr (.inr h)
  rintro (left|mid|right)
  · exact ⟨0,(span_contains _ _ _).mpr left⟩
  · exact ⟨1,(span_contains _ _ _).mpr mid⟩
  exact ⟨2,(span_contains _ _ _).mpr right⟩

theorem pages_eq (m q l r lo hi : Nat) :
    test true (pages m q l r lo hi) = value (window q (skip m l r) lo hi) := by
  funext c
  apply Bool.eq_iff_iff.mpr
  change marked _ c = true ↔ _
  rw [in_pages]
  cases c with
  | inl x =>
    have hx : x.val < m+1 := x.isLt
    change _ ↔ decide (x.val < l ∨ r < x.val) = true
    simp only [address,decide_eq_true_eq]
    omega
  | inr j =>
    change _ ↔ decide (lo ≤ j.val+1 ∧ j.val+1 ≤ hi) = true
    simp only [address,decide_eq_true_eq]
    omega

theorem Opened.fits (h : Opened t q (skip m l r) lo hi)
    (wallet : (window q (skip m l r) lo hi).OutsideWallet t.log k) : Fits 3 q k t := by
  refine ⟨true,pages m q l r lo hi,?_⟩
  rw [pages_eq]
  exact h.serve wallet

theorem rows_eq (m q lo hi : Nat) :
    test true (fun _ : Fin 1 ↦ span m q (m+1+max lo 1) (m+1+hi)) =
      value (window q (fun _ : User m ↦ false) lo hi) := by
  funext c
  apply Bool.eq_iff_iff.mpr
  change marked _ c = true ↔ _
  rw [marked_iff]
  simp only [span_contains,exists_const]
  cases c with
  | inl x =>
    have hx : x.val < m+1 := x.isLt
    change _ ↔ false = true
    simp only [address,Bool.false_eq_true]
    rw [iff_false]
    intro h
    have : 1 ≤ max lo 1 := le_max_right _ _
    omega
  | inr j =>
    change _ ↔ decide (lo ≤ j.val+1 ∧ j.val+1 ≤ hi) = true
    simp only [address,decide_eq_true_eq]
    omega

theorem Opened.only_rows (h : Opened t q (fun _ ↦ false) lo hi)
    (wallet : (window q (fun _ ↦ false) lo hi).OutsideWallet t.log k) : Fits 1 q k t := by
  refine ⟨true,(fun _ : Fin 1 ↦ span m q (m+1+max lo 1) (m+1+hi)),?_⟩
  rw [rows_eq]
  exact h.serve wallet

end Observe.Windows.Chrono

end Proofs.BeeKEM.Security.Live.Agreement
