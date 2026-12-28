module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsChrono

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

open Cross.Projection

def cut (q h : Nat) (c : Coord m q) : Bool :=
  decide (address c ≤ m+1+h)

def cutSpan (m q h : Nat) : Spans m q 1 :=
  fun _ ↦ (0,⟨min (m+1+h) (last m q),Nat.lt_succ_of_le (min_le_right _ _)⟩)

theorem cut_eq (h : Nat) :
    test true (cutSpan m q h) = cut (m := m) q h := by
  funext c
  apply Bool.eq_iff_iff.mpr
  change marked _ c = true ↔ _
  rw [marked_iff,cut,decide_eq_true_eq]
  simp [cutSpan,le_min_iff,address_le]

def Upper (q : Nat) (t : Trace m) (h : Nat) : Prop :=
  ∀ i : Wide.Slot q, Common.Targets (Common.all m) t.log i → i.val+1 ≤ h

variable {h : Nat}

theorem Upper.covers (bound : Upper q t h) (j : Wide.Slot q)
    (hit : need q t (.inr j) = true) : j.val+1 ≤ h := by
  obtain ⟨i,asked,path⟩ := Common.least_row.mp hit
  refine le_trans ?_ (bound i asked)
  rcases Finset.mem_insert.mp path.in_view with eq | earlier
  · exact eq.le
  exact (t.dag.ranked earlier).le

def Delivered (t : Trace m) (h : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log →
    (∃ d, Checkpoint t.log d ∧ d ∈ s ∧
      ∀ j ∈ s, Query.update x j ∈ t.log → d ∈ t.dag.past j → Scan.lastAdd t.log s x < j) ∧
    ∀ j ∈ s, Query.update x j ∈ t.log → j ≤ h →
      ∃ d, Checkpoint t.log d ∧ d ∈ s ∧ d ∉ t.dag.past j

def before (m q h : Nat) : Mask m q := ⟨fun _ ↦ true, fun j ↦ decide (j.val+1 ≤ h)⟩

theorem before_eq (h : Nat) :
    value (before m q h) = cut (m := m) q h := by
  funext c
  cases c with
  | inl x =>
    have le : x.val+1 ≤ m+1+h := (Nat.succ_le_of_lt x.isLt).trans (Nat.le_add_right _ _)
    simp [before,cut,address,value,le]
  | inr j => simp [before,cut,address,value]

theorem Delivered.fits (bound : Upper q t h) (ok : Delivered t h)
    (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log) : Fits 1 q k t := by
  have certified : Observed (before m q h) t.dag t.log := by
    intro x s leak
    obtain ⟨leaf,row⟩ := ok x s leak
    exact ⟨fun _ ↦ leaf,fun _ mark mem up ↦ row _ mem up (of_decide_eq_true mark)⟩
  refine ⟨true,cutSpan m q h,?_⟩
  rw [cut_eq,← before_eq]
  intro c
  refine ⟨?_,Labeling.wallet_iff_permitted.mp (certified.uniform log k safe) c⟩
  cases c with
  | inl x => exact fun _ ↦ rfl
  | inr j => exact fun hit ↦ decide_eq_true (bound.covers j hit)

def Initial (t : Trace m) (x : User m) (s : View) : Prop :=
  JoinedFirst t.log x ∨ Through t.log s (Scan.lastAdd t.log s x)

theorem Delivered.of_through (log : Actual t.dag t.log)
    (endpoints : ∀ x s, Query.compromise x s ∈ t.log →
      Through t.log s h ∧ Initial t x s) : Delivered t h := by
  intro x s leak
  obtain ⟨done,init⟩ := endpoints x s leak
  refine ⟨?_,fun _ _ _ le ↦ done.row le t.dag⟩
  rcases init with one|later
  · exact done.initial log leak (.inl one)
  exact later.initial log leak (.inr le_rfl)

def Empty (q : Nat) (t : Trace m) : Prop :=
  ∀ j : Wide.Slot q, ¬Common.Targets (Common.all m) t.log j

theorem empty (none : Empty q t) : Fits 1 q k t := by
  let p : Spans m q 1 := fun _ ↦ (0,0)
  have no (c : Coord m q) : test true p c = false := by
    apply Bool.eq_false_iff.mpr
    intro yes
    obtain ⟨_,_,le⟩ := marked_iff.mp yes
    exact (address_pos c).not_ge le
  refine ⟨true,p,fun c ↦ ?_⟩
  rw [no]
  refine ⟨fun hit ↦ ?_,fun h ↦ (Bool.false_ne_true h).elim⟩
  cases c with
  | inl x =>
    obtain ⟨i,present,_⟩ := Common.least_initial.mp hit
    exact (none i present).elim
  | inr j =>
    obtain ⟨i,present,_⟩ := Common.least_row.mp hit
    exact (none i present).elim

theorem through (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (ok : ∀ x s, Query.compromise x s ∈ t.log → ∀ i : Wide.Slot q,
      Common.Targets (Common.all m) t.log i →
      Through t.log s (i.val+1) ∧ Initial t x s) : Fits 1 q k t := by
  classical
  let L := Finset.univ.filter (Common.Targets (Common.all m) t.log : Wide.Slot q → Prop)
  have mem (i : Wide.Slot q) : i ∈ L ↔ Common.Targets (Common.all m) t.log i := by
    simp [L]
  by_cases used : L.Nonempty
  · let i := L.max' used
    have upper : Upper q t (i.val+1) :=
      fun j hj ↦ Nat.succ_le_succ (L.le_max' j ((mem j).mpr hj))
    exact Delivered.fits upper (Delivered.of_through log.toActual
      fun x s leak ↦ ok x s leak i ((mem i).mp (L.max'_mem used))) log safe
  exact empty fun i hit ↦ used ⟨i,(mem i).mpr hit⟩

theorem single (log : EntryLog t.dag t.log) (safe : BeePred t.dag k t.log)
    (single : ∀ j : Wide.Slot q, Common.Targets (Common.all m) t.log j → j = i)
    (ok : ∀ x s, Query.compromise x s ∈ t.log → i.val+1 ∈ s ∧ Initial t x s) :
    Fits 1 q k t := by
  apply through log safe
  intro x s leak j ask
  obtain rfl := single j ask
  exact ⟨⟨_,ask.checkpoint,(ok x s leak).1,le_rfl⟩,(ok x s leak).2⟩

end Observe.Windows.Chrono

end Proofs.BeeKEM.Security.Live.Agreement
