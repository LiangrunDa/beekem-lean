module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoRecover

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

variable {l r lo hi : Nat}

def pending (k : Nat) (t : Trace m) : Finset (User m) :=
  Finset.univ.filter fun x ↦ Labeling.permitted (q := 0) k t (.inl x) = false

theorem mem_pending :
    x ∈ pending k t ↔ Labeling.permitted (q := q) k t (.inl x) = false := by
  rw [pending,Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

def lower (k : Nat) (t : Trace m) : Nat :=
  if h : (pending k t).Nonempty then ((pending k t).min' h).val else 1

def upper (k : Nat) (t : Trace m) : Nat :=
  if h : (pending k t).Nonempty then ((pending k t).max' h).val else 0

def keep (k : Nat) (t : Trace m) : User m → Bool := skip m (lower k t) (upper k t)

theorem keep_permitted (ok : keep k t x = true) :
    Labeling.permitted (q := q) k t (.inl x) = true := by
  apply Bool.eq_true_of_not_eq_false
  intro no
  have mem := mem_pending.mpr no
  have h : (pending k t).Nonempty := ⟨x,mem⟩
  have a : lower k t ≤ x.val := by
    rw [lower,dite_eq_left h]
    exact Finset.min'_le _ _ mem
  have b : x.val ≤ upper k t := by
    rw [upper,dite_eq_left h]
    exact Finset.le_max' _ _ mem
  exact (of_decide_eq_true ok).elim a.not_gt b.not_gt

theorem keep_maximal
    (ok : ∀ y, skip m l r y = true → Labeling.permitted (q := q) k t (.inl y) = true)
    (selected : skip m l r x = true) : keep k t x = true := by
  have inside (y : User m) (mem : y ∈ pending k t) : l ≤ y.val ∧ y.val ≤ r := by
    have bad := (mem_pending (q := q)).mp mem
    have no : ¬ (y.val < l ∨ r < y.val) :=
      fun h ↦ Bool.false_ne_true (bad.symm.trans (ok y (decide_eq_true h)))
    omega
  have sx := of_decide_eq_true selected
  apply decide_eq_true
  by_cases h : (pending k t).Nonempty
  · have lo := (inside _ ((pending k t).min'_mem h)).1
    have hi := (inside _ ((pending k t).max'_mem h)).2
    rw [lower,upper,dite_eq_left h,dite_eq_left h]
    omega
  rw [lower,upper,dite_eq_right h,dite_eq_right h]
  omega

def preceding (k : Nat) (t : Trace m) (i : Wide.Slot q) : Finset (Wide.Slot q) :=
  Finset.univ.filter fun j ↦ j < i ∧ Labeling.permitted k t (.inr j) = false

theorem mem_preceding : j ∈ preceding k t i ↔
    j < i ∧ Labeling.permitted k t (.inr j) = false := by
  simp [preceding]

def start (k : Nat) (t : Trace m) (i : Wide.Slot q) : Nat :=
  (preceding k t i).sup (fun j ↦ j.val+2)

theorem start_le (k : Nat) (t : Trace m) (i : Wide.Slot q) : start k t i ≤ i.val+1 :=
  Finset.sup_le fun _ mem ↦ Nat.succ_le_succ (mem_preceding.mp mem).1

theorem old_lt (mem : j ∈ preceding k t i) : j.val+1 < start k t i :=
  Finset.le_sup (f := fun j : Wide.Slot q ↦ j.val+2) mem

theorem target_permitted (log : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (hit : Common.Targets (Common.all m) t.log i) :
    Labeling.permitted k t (.inr i) = true :=
  Labeling.permitted_row.mpr fun _ _ leak seen up ↦
    (Cross.Projection.Forward.Ready.self hit.checkpoint.1 seen up).aged log safe leak seen up

theorem row_permitted (allow : Labeling.permitted k t (.inr i) = true)
    (low : start k t i ≤ j.val+1) (high : j.val+1 ≤ i.val+1) :
    Labeling.permitted k t (.inr j) = true := by
  rcases lt_or_eq_of_le (show j ≤ i from Nat.le_of_succ_le_succ high) with lt|eq
  · exact Bool.eq_true_of_not_eq_false fun no ↦
      low.not_gt (old_lt (mem_preceding.mpr ⟨lt,no⟩))
  exact eq.symm ▸ allow

def canonical (k : Nat) (t : Trace m) (i : Wide.Slot q) : Mask m q :=
  window q (keep k t) (start k t i) (i.val+1)

theorem canonical_wallet (allow : Labeling.permitted k t (.inr i) = true) :
    (canonical k t i).OutsideWallet t.log k := by
  apply Labeling.wallet_iff_permitted.mpr
  intro c yes
  cases c with
  | inl x => exact keep_permitted yes
  | inr j =>
    have h : start k t i ≤ j.val+1 ∧ j.val+1 ≤ i.val+1 := of_decide_eq_true yes
    exact row_permitted allow h.1 h.2

theorem start_earliest {f : User m → Bool}
    (ok : (window q f lo hi).OutsideWallet t.log k) (right : i.val+1 ≤ hi) :
    start k t i ≤ lo := by
  apply Finset.sup_le
  intro j mem
  obtain ⟨lt,bad⟩ := mem_preceding.mp mem
  by_contra! missed
  have left : lo ≤ j.val+1 := Nat.le_of_lt_succ missed
  have le : j.val+1 ≤ hi := (Nat.succ_le_succ lt.le).trans right
  exact Bool.false_ne_true (bad.symm.trans
    (Labeling.wallet_iff_permitted.mp ok (.inr j) (decide_eq_true ⟨left,le⟩)))

end Observe.Windows.Chrono

end Proofs.BeeKEM.Security.Live.Agreement
