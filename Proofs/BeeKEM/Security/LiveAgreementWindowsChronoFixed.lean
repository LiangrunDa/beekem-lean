module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoCut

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

def Only (t : Trace m) (i : Wide.Slot q) : Prop :=
  ∀ j : Wide.Slot q, Common.Targets (Common.all m) t.log j → j = i

def Separated (k : Nat) (t : Trace m) (i : Wide.Slot q) : Prop :=
  (∀ x, RosterNeeds t.dag t.log i x → keep k t x = true) ∧
  ∀ j, RosterDepends t.dag t.log i j → start k t i ≤ j.val+1

def Local (k : Nat) (t : Trace m) (i : Wide.Slot q) : Prop :=
  ∀ b, Relevant t i b → start k t i ≤ b.val+1 → Recent t (keep k t) (start k t i) b

theorem local_of_current
    (h : ∀ b, Relevant t i b → start k t i ≤ b.val+1 →
      Current t (keep k t) (start k t i) b) : Local k t i :=
  fun b relevant active ↦ (h b relevant active).recent

theorem Local.separated (h : Local k t i) : Separated k t i := by
  have sweep : Sweep t (keep k t) (start k t i) i := ⟨start_le ..,h⟩
  exact ⟨fun _ ↦ sweep.initial,fun _ ↦ sweep.low⟩

theorem Only.upper (only : Only t i) : Upper q t (i.val+1) :=
  fun j tj ↦ (only j tj ▸ le_rfl : j.val+1 ≤ i.val+1)

theorem Separated.canonical_serves (ok : Separated k t i) (only : Only t i)
    (allow : Labeling.permitted k t (.inr i) = true) :
    Serves k t (value (canonical k t i)) := by
  intro c
  refine ⟨?_,Labeling.wallet_iff_permitted.mp (canonical_wallet allow) c⟩
  intro hit
  cases c with
  | inl x =>
    obtain ⟨j,present,need⟩ := Common.least_initial.mp hit
    obtain rfl := only j present
    exact ok.1 _ need
  | inr j =>
    obtain ⟨a,present,path⟩ := Common.least_row.mp hit
    obtain rfl := only a present
    exact decide_eq_true ⟨ok.2 _ path,only.upper.covers j hit⟩

def Possible (k : Nat) (t : Trace m) (q : Nat) : Prop :=
  ∃ l r lo hi, Serves k t (value (window q (skip m l r) lo hi))

theorem Possible.separated (ok : Possible k t q) (hit : Common.Targets (Common.all m) t.log i) :
    Separated k t i := by
  obtain ⟨l,r,lo,hi,yes⟩ := ok
  have wallet : (window q (skip m l r) lo hi).OutsideWallet t.log k :=
    Labeling.wallet_iff_permitted.mpr fun c ↦ (yes c).2
  have selected (j : Wide.Slot q) (path : RosterDepends t.dag t.log i j) :
      lo ≤ j.val+1 ∧ j.val+1 ≤ hi :=
    of_decide_eq_true ((yes (.inr j)).1 (Common.least_row.mpr ⟨i,hit,path⟩))
  refine ⟨fun x need ↦ ?_,fun j path ↦
    (start_earliest wallet (selected i .refl).2).trans (selected j path).1⟩
  exact keep_maximal (q := q) (l := l) (r := r) (fun y ↦ (yes (.inl y)).2)
    ((yes (.inl x)).1 (Common.least_initial.mpr ⟨i,hit,need⟩))

theorem canonical_iff (hit : Common.Targets (Common.all m) t.log i)
    (only : Only t i) (log : Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    Possible k t q ↔ Serves k t (value (canonical k t i)) :=
  ⟨fun ok ↦ (ok.separated hit).canonical_serves only (target_permitted log safe hit),
    fun ok ↦ ⟨_,_,_,_,ok⟩⟩

theorem possible_iff (hit : Common.Targets (Common.all m) t.log i)
    (only : Only t i) (log : Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    Possible k t q ↔ Separated k t i :=
  ⟨fun ok ↦ ok.separated hit,
    fun ok ↦ (canonical_iff hit only log safe).mpr
      (ok.canonical_serves only (target_permitted log safe hit))⟩

theorem Possible.fits (ok : Possible k t q) : Fits 3 q k t := by
  obtain ⟨l,r,lo,hi,yes⟩ := ok
  refine ⟨true,pages m q l r lo hi,?_⟩
  rwa [pages_eq]

theorem fixed (log : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (only : Only t i) (ok : Common.Targets (Common.all m) t.log i → Separated k t i) :
    Fits 3 q k t := by
  by_cases hit : Common.Targets (Common.all m) t.log i
  · exact ((possible_iff hit only log safe).mpr (ok hit)).fits
  have none : Empty q t := fun j tj ↦ hit (only j tj ▸ tj)
  exact (empty none).increase (by decide)

theorem local_once (log : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (one : challengeCount t.log ≤ 1)
    (ok : ∀ i : Wide.Slot q, Common.Targets (Common.all m) t.log i → Local k t i) :
    Fits 3 q k t := by
  by_cases any : ∃ i : Wide.Slot q, Common.Targets (Common.all m) t.log i
  · obtain ⟨i,hit⟩ := any
    exact fixed log safe (i := i) (fun _ hj ↦ Phase.Private.Single.unique one hj hit)
      fun h ↦ (ok i h).separated
  exact (empty (q := q) (t := t) fun i hit ↦ any ⟨i,hit⟩).increase (by decide)

end Observe.Windows.Chrono

end Proofs.BeeKEM.Security.Live.Agreement
