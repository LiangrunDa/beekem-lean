module

public import Proofs.BeeKEM.Security.GeneralRecoveryForest
public import Proofs.BeeKEM.Security.LotteryClear

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery

open Timing IdealSecret SingleChallenge

variable {m q k : Nat} {t : Transcript (User m)}

theorem clear_iff_combined :
    clear q k t = true ↔
      (Game.Accept k true t → (combined q t.dag t.log).OutsideWallet t.log k) := by
  rw [clear_iff]
  constructor
  · intro all good
    exact combined_iff.mpr fun i point ↦ all i ⟨good, point.1, point.2.2⟩
  · intro wallet i score
    exact combined_iff.mp (wallet score.1) i ⟨score.2.1, Nat.succ_pos _, score.2.2⟩

theorem clear_iff_review (log : EntryLog t.dag t.log) :
    clear q k t = true ↔ ∀ i : Slot q, Screen.Accept k i.val t → Review t.dag t.log k i := by
  rw [clear_iff]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro score
  rw [Timing.review_iff log score.1.1 ⟨score.2.1, Nat.succ_pos _, score.2.2⟩,
    Scan.walletClear, Scan.outsideWallet_iff]

theorem clear_of_selective (log : EntryLog t.dag t.log)
    (policy : ∀ i : Slot q, Screen.Accept k i.val t → Selective t.dag t.log i) :
    clear q k t = true :=
  (clear_iff_review log).mpr fun i score ↦
    (policy i score).review log ⟨score.2.1, Nat.succ_pos _, score.2.2⟩

theorem clear_of_delivery (log : EntryLog t.dag t.log)
    (policy : ∀ i : Slot q, Screen.Accept k i.val t → Delivery t.dag t.log i) :
    clear q k t = true :=
  (clear_iff_review log).mpr fun i score ↦
    (policy i score).review log.toActual ⟨score.2.1, Nat.succ_pos _, score.2.2⟩

theorem clear_of_schedule (log : EntryLog t.dag t.log)
    (policy : ∀ i : Slot q, Screen.Accept k i.val t → Schedule t.dag t.log i) :
    clear q k t = true :=
  clear_of_selective log fun i score ↦ (policy i score).selective log

theorem clear_iff_shared :
    clear q k t = true ↔ (Game.Accept k true t →
      ∃ T : Mask m q, (∀ i, Checkpoint t.log (i.val+1) → T.row i = true) ∧
        T.Rostered t.dag t.log ∧ T.OutsideWallet t.log k) := by
  rw [clear_iff_combined, combined_exists]

theorem clear_of_critical (log : EntryLog t.dag t.log)
    (ok : clear q (Scan.critical t.dag t.log) t = true) : clear q k t = true := by
  apply clear_iff_combined.mpr
  intro good
  have free := clear_iff_combined.mp ok ⟨Scan.critical_safe log good.1, good.2⟩
  exact Scan.critical_uniform free k good.1

theorem critical_iff_all (log : EntryLog t.dag t.log) :
    clear q (Scan.critical t.dag t.log) t = true ↔ ∀ n, clear q n t = true :=
  ⟨fun ok _ ↦ clear_of_critical log ok, fun all ↦ all _⟩

def uniformCheck (q : Nat) (t : Transcript (User m)) : Bool :=
  !t.guess || Scan.uniformWallet (combined q t.dag t.log) t.dag t.log

theorem uniformCheck_iff : uniformCheck q t = true ↔ ∀ n, clear q n t = true := by
  simp only [uniformCheck, Bool.or_eq_true, Bool.not_eq_true', Scan.uniformWallet_iff,
    Mask.UniformWallet, clear_iff_combined, Game.Accept]
  cases t.guess <;> simp

theorem uniformCheck_eq (log : EntryLog t.dag t.log) :
    uniformCheck q t = clear q (Scan.critical t.dag t.log) t := by
  rw [Bool.eq_iff_iff, uniformCheck_iff, critical_iff_all log]

section Actual

variable {P : Suite} {n : Nat} {Ω : Type} (D : Data (User m) Ω P n)
  (f : Transform Ω n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
  (B : Player P n m)

local notation "run" => Public.visible (Game.run (Source.game (Data.derived D f)) B k w ω)

theorem clear_derived_iff_review :
    clear q k (run) = true ↔ ∀ i : Slot q, Screen.Accept k i.val (run) →
      Review (run).dag (run).log k i :=
  clear_iff_review (entries_derived D k ω w B f)

theorem clear_derived_of_selective
    (policy : ∀ i : Slot q, Screen.Accept k i.val (run) → Selective (run).dag (run).log i) :
    clear q k (run) = true :=
  clear_of_selective (entries_derived D k ω w B f) policy

theorem clear_derived_of_critical
    (ok : clear q (Scan.critical (run).dag (run).log) (run) = true) : clear q k (run) = true :=
  clear_of_critical (entries_derived D k ω w B f) ok

end Actual

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery
