module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

variable {use : Common.Access m} {z : Index m q r}

def count (q k : Nat) (use : Common.Access m) (t : Transcript (User m)) (b : Bool) : Nat :=
  let X := Common.least q use t
  let Y := retained q k t.log
  if b then (labels t.log X Y).card else (labels t.log Y X).card

def minimum (q k : Nat) (use : Common.Access m) (t : Transcript (User m)) :=
  min (count q k use t true) (count q k use t false)

def Fits (k : Nat) (use : Common.Access m) (t : Transcript (User m)) (z : Index m q r) : Prop :=
  Sub (Common.least q use t) (candidate t z) ∧ (candidate t z).OutsideWallet t.log k

theorem fits_on {b : Bool}
    (eq : candidate t z = if b then flip (plain t c) else plain t c) :
    Fits k use t z ↔ if b then matchesBook t c (Common.least q use t) (retained q k t.log)
      else matchesBook t c (retained q k t.log) (Common.least q use t) := by
  rw [Fits,eq,wallet_iff]
  cases b
  · rw [ite_eq_right Bool.false_ne_true,ite_eq_right Bool.false_ne_true]
    exact ⟨fun h ↦ ⟨sub_flip.mp h.2,h.1⟩,fun h ↦ ⟨h.2,sub_flip.mpr h.1⟩⟩
  · rw [ite_eq_left rfl,ite_eq_left rfl]
    rw [matchesBook]
    exact and_congr Iff.rfl (sub_flip.trans (by rw [flip_flip]))

theorem Fits.clear (h : Fits k use t z) : Common.clear q use k t = true :=
  clear_iff.mpr (sub_trans h.1 (wallet_iff.mp h.2))

theorem Fits.size (h : Fits k use t z) (actual : Serial 1 t.log) :
    count q k use t (forward z) ≤ r := by
  have ok := (fits_on (candidate_eq t z)).mp h
  rw [count]
  cases b : forward z <;> rw [b] at ok <;> exact labels_bound actual ok

theorem enough_side (actual : Serial 1 t.log)
    (clear : Common.clear q use k t = true) {b : Bool} (small : count q k use t b ≤ r) :
    ∃ c : Book m q r, Fits k use t (idOf b c) := by
  have h := clear_iff.mp clear
  cases b
  · refine ⟨printBook r t.log (retained q k t.log) (Common.least q use t),(fits_on (candidate_id _ _ _)).mpr ?_⟩
    exact print_ok actual active_retained (sub_flip.mp h) small
  · refine ⟨printBook r t.log (Common.least q use t) (retained q k t.log),(fits_on (candidate_id _ _ _)).mpr ?_⟩
    exact print_ok actual active_least h small

theorem fits_iff (actual : Serial 1 t.log) :
    (∃ z : Index m q r, Fits k use t z) ↔
      Common.clear q use k t = true ∧ minimum q k use t ≤ r := by
  constructor
  · rintro ⟨z,h⟩
    refine ⟨h.clear,?_⟩
    have small := h.size actual
    cases b : forward z <;> rw [b] at small
    · exact min_le_of_right_le small
    · exact min_le_of_left_le small
  · rintro ⟨clear,small⟩
    rcases min_le_iff.mp small with lt | lt <;>
      obtain ⟨c,h⟩ := enough_side actual clear lt <;> exact ⟨_,h⟩

def Available (r q k : Nat) (use : Common.Access m) (t : Transcript (User m)) : Prop :=
  ∃ z : Index m q r, ValidMask use k t (final t z)

theorem covered_iff (actual : Replayed t) (small : minimum q k use t ≤ r) :
    Available r q k use t ↔ Common.clear q use k t = true := by
  constructor
  · rintro ⟨z,h⟩
    exact Common.clear_iff.mpr ⟨_,h⟩
  · intro clear
    obtain ⟨z,h⟩ := (fits_iff actual.serial).mpr ⟨clear,small⟩
    exact ⟨z,selects actual h.1 h.2⟩

theorem fits_duties (actual : Replayed t) (log : RealLog t.dag t.log)
    (pos : 0 < k) (accepted : Game.Accept k true t) :
    (∃ z : Index m q r, Fits k (Common.all m) t z) ↔
      DutiesAt q k t ∧ minimum q k (Common.all m) t ≤ r := by
  rw [fits_iff actual.serial,DutiesAt,← Lottery.clear_iff_duties log pos,Common.lottery_clear_iff]
  exact and_congr (Iff.intro (fun h _ ↦ h) (fun h ↦ h accepted)) Iff.rfl

theorem available_duties (actual : Replayed t) (log : RealLog t.dag t.log)
    (pos : 0 < k) (small : Game.Accept k true t → minimum q k (Common.all m) t ≤ r) :
    (Game.Accept k true t → Available r q k (Common.all m) t) ↔ DutiesAt q k t := by
  rw [DutiesAt,← Lottery.clear_iff_duties log pos,Common.lottery_clear_iff]
  exact forall_congr' fun h ↦ covered_iff actual (small h)

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
