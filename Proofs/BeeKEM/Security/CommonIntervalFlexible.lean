module

public import Proofs.BeeKEM.Security.CommonIntervalReleased
public import Proofs.BeeKEM.Security.CommonIntervalRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Suite} {m q k h n : Nat} {use : Access m} {t : Transcript (User m)}
  {lo hi : Slot q} {u : Option (User m)}

theorem valid_of_suffix (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (top : Latest use t.log hi) (after : After use t.log lo)
    (active : Refresh t.dag t.log u lo hi)
    (wallet : Timing.BySuffix (Select.Interval.mask u lo hi) t.dag t.log) :
    ValidMask use k t (Select.Interval.mask u lo hi) := by
  have le := after _ top.hit
  exact ⟨fun i target ↦ (Select.Interval.row_iff le).mpr ⟨after i target, top.last i target⟩,
    active.rostered le, wallet.uniform log k safe⟩

theorem valid_of_refresh (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (top : Latest use t.log hi) (after : After use t.log lo)
    (active : Refresh t.dag t.log u lo hi) (wallet : Released t.dag t.log u lo hi) :
    ValidMask use k t (Select.Interval.mask u lo hi) :=
  valid_of_suffix log safe top after active (wallet.bySuffix (after _ top.hit) log)

def Flexible (q : Nat) (use : Access m) (t : Transcript (User m)) : Prop :=
  ∀ hi : Slot q, Latest use t.log hi →
    ∃ u lo, After use t.log lo ∧ Refresh t.dag t.log u lo hi ∧ Released t.dag t.log u lo hi

theorem Covers.flexible (cover : Covers q use t) : Flexible q use t := by
  intro i top
  have pt : Timing.Checkpoint t.log (i.val+1) := ⟨top.asked, Nat.succ_pos _, top.hit.2⟩
  rcases cover i top with late | ⟨lo, x, after, r⟩
  · exact ⟨none, 0, fun _ _ ↦ Fin.zero_le _, Refresh.full _ _ _, Released.of_late pt late⟩
  · exact ⟨some x, lo, after, Refresh.of_recovery r, Released.of_recovery pt r⟩

theorem Flexible.exists_mask (cover : Flexible q use t) (log : Timing.Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) : ∃ r, ValidMask use k t ((menu m q).mask r) := by
  by_cases hit : ∃ i : Slot q, Targets use t.log i
  · obtain ⟨i, top⟩ := exists_latest hit
    obtain ⟨omitUser, left, after, active, wallet⟩ := cover i top
    refine ⟨index omitUser left i, ?_⟩
    rw [entry]
    exact valid_of_refresh log safe top after active wallet
  · exact ⟨0, valid_of_empty hit⟩

theorem Flexible.chosen (cover : Flexible q use t) (log : Timing.Actual t.dag t.log)
    (safe : BeePred t.dag k t.log) : (menu m q).chosen k use t = true :=
  ((menu m q).chosen_iff k use t).mpr (cover.exists_mask log safe)

section Trace

variable {Ω : Type} (D : Data (User m) Ω P n) (f : Transform Ω n)
  (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (B : Player P n m)

local notation "run" => Public.visible (Game.run (Source.game (Data.derived D f)) B k w ω)

theorem flexible_derived (safe : BeePred (run).dag k (run).log)
    (cover : Flexible q use (run)) : (menu m q).chosen k use (run) = true :=
  cover.chosen (Timing.actual_derived D k ω w B f) safe

end Trace

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
  [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

def FlexibleRuns (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (S : Sources P Unit)
    (A : Derived.Tagged P n m q) (k : Nat) (use : Access m) : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let D := generate m q h hh K e
    let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
    Game.Accept k true t → Flexible q use t

variable {hh : 0 < h} {K : Keys P} {e : P.SK ↪ Bits n} {f : Transform (Draw P m q h) n}
  {S : Sources P Unit} {A : Derived.Tagged P n m q}

theorem Covered.flexible (ok : Covered hh K e f S A k use) : FlexibleRuns hh K e f S A k use :=
  ok.mono fun _ covers y score ↦ (covers y score).flexible

theorem FlexibleRuns.missed (ok : FlexibleRuns hh K e f S A k use) :
    Residual.missed ((menu m q).chosen k use) hh K e f S A k false = 0 := by
  apply Residual.missed_eq_zero
  refine ok.mono fun x covers y score ↦ ?_
  exact flexible_derived _ _ k (x,y) _ _ score.1 (covers y score)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]

theorem FlexibleRuns.gap (ok : FlexibleRuns hh K e f S A k use) :
    Residual.gap ((menu m q).chosen k use) hh K e f S A k = 0 :=
  Residual.diff_zero _ _ _ _ _ _ ok.missed

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Interval
