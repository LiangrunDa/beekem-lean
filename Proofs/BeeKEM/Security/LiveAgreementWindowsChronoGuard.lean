module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsChronoStage
public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossForwardBound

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

open Cross.Projection.Forward

variable {lo hi l r : Nat} {keep : User m → Bool}

def Quiet (t : Trace m) (keep : User m → Bool) (lo hi : Nat) (x : User m) (s : View) : Prop :=
  keep x = false ∧ ∀ j ∈ s, Query.update x j ∈ t.log → j ≤ hi → j < lo

def Guard (t : Trace m) (keep : User m → Bool) (lo hi : Nat) (x : User m) (s : View) : Prop :=
  Quiet t keep lo hi x s ∨
  (Through t.log s hi ∧ (keep x = true → Initial t x s)) ∨
  ∃ d, Witness t.dag t.log d x s ∧
    (keep x = true → JoinsBefore t.dag t.log d s x) ∧
    ∀ j ∈ s, Query.update x j ∈ t.log → lo ≤ j → j ≤ hi → j ∈ t.dag.atEvent d

def Guarded (t : Trace m) (keep : User m → Bool) (lo hi : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ t.log → Guard t keep lo hi x s

theorem Guard.initial (ok : Guard t keep lo hi x s)
    (log : Actual t.dag t.log) (leak : Query.compromise x s ∈ t.log)
    (selected : keep x = true) :
    Available t x s ∨ Suffix t.dag t.log x s (Scan.lastAdd t.log s x) := by
  rcases ok with quiet | ⟨⟨d,point,seen,_⟩,init⟩ | ⟨d,w,ord,_⟩
  · exact (Bool.false_ne_true (quiet.1.symm.trans selected)).elim
  · rcases init selected with first|⟨e,ept,got,prev⟩
    · refine .inl ⟨d,witness_of_not_early point.1 ?_,
        (first.in_order (log.positive x s leak)).before _ _⟩
      exact fun old ↦ t.dag.not_past d (old d seen point.2.2)
    exact .inr (Suffix.of_number ept got (log.closed x s leak) prev)
  exact .inl ⟨d,w,ord selected⟩

theorem Guard.row (ok : Guard t keep lo hi x s)
    (log : Actual t.dag t.log) (leak : Query.compromise x s ∈ t.log)
    (left : lo ≤ j.val+1) (right : j.val+1 ≤ hi)
    (mem : j.val+1 ∈ s) (up : Query.update x (j.val+1) ∈ t.log) :
    Cross.Projection.Forward.Ready t x s j ∨ Suffix t.dag t.log x s (j.val+1) := by
  rcases ok with quiet | ⟨⟨d,point,seen,prev⟩,_⟩ | ⟨d,w,_,all⟩
  · exact ((quiet.2 _ mem up right).not_ge left).elim
  · exact .inr (Suffix.of_number point seen (log.closed x s leak) (right.trans prev))
  exact .inl ⟨d,w,all _ mem up left right⟩

theorem Guarded.wallet (ok : Guarded t keep lo hi)
    (log : Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    (window q keep lo hi).OutsideWallet t.log k := by
  apply Labeling.wallet_iff_permitted.mpr
  intro c selected
  apply confirmed _ log safe
  cases c with
  | inl x => exact fun s leak ↦ (ok x s leak).initial log leak selected
  | inr j =>
    have h : lo ≤ j.val+1 ∧ j.val+1 ≤ hi := of_decide_eq_true selected
    exact fun x s leak ↦ (ok x s leak).row log leak h.1 h.2

theorem Guard.of_separate (hit : Common.Targets (Common.all m) t.log i)
    (late : ¬ Early t.dag t.log (i.val+1) s)
    (ord : keep x = true → JoinsBefore t.dag t.log (i.val+1) s x)
    (rows : ∀ j ∈ s, Query.update x j ∈ t.log → lo ≤ j → j ≤ hi →
      j ∈ t.dag.atEvent (i.val+1)) : Guard t keep lo hi x s :=
  .inr (.inr ⟨_,witness_of_not_early hit.checkpoint.1 late,ord,rows⟩)

theorem Guard.of_seen (hit : Common.Targets (Common.all m) t.log i)
    (got : i.val+1 ∈ s) (ord : keep x = true → Initial t x s) :
    Guard t keep lo (i.val+1) x s :=
  .inr (.inl ⟨⟨_,hit.checkpoint,got,le_rfl⟩,ord⟩)

theorem recovery (log : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (openings : Opened t q (skip m l r) lo hi)
    (ok : Guarded t (skip m l r) lo hi) : Fits 3 q k t :=
  openings.fits (ok.wallet log safe)

theorem without_initial (log : Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (openings : Opened t q (fun _ ↦ false) lo hi)
    (ok : Guarded t (fun _ ↦ false) lo hi) : Fits 1 q k t :=
  openings.only_rows (ok.wallet log safe)

end Observe.Windows.Chrono

end Proofs.BeeKEM.Security.Live.Agreement
