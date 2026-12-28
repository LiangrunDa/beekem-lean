module

public import Proofs.BeeKEM.Security.GeneralRecoveryLottery
public import Proofs.BeeKEM.Security.LotteryCostCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open MeasureTheory IdealSecret SingleChallenge Timing Batch.Path

variable {P : Nat → Suite} {bits m q h : Nat → Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

abbrev Check (m q : Nat → Nat) :=
  ∀ z, DAG → List (Query (User (m z))) → Nat → Slot (q z) → Prop

def Scored (test : Check m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ b, ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k (fun _ ↦ b) (x,y))
    ∀ i : Slot (q z), Screen.Accept k i.val t → test z t.dag t.log k i

variable {hh K e S f A} {test other : Check m q}

theorem Scored.mono (h : Scored hh K e S f A test)
    (use : ∀ z g qs k i, EntryLog g qs → BeePred g k qs → Checkpoint qs (i.val+1) →
      test z g qs k i → other z g qs k i) :
    Scored hh K e S f A other := by
  intro z k pos b
  refine (h z k pos b).mono fun x ok y i score ↦ ?_
  exact use z _ _ k i (entries_derived _ k (x,y) (fun _ ↦ b) (A z (Derived.tags x)) (f z))
    score.1.1 ⟨score.2.1, Nat.succ_pos _, score.2.2⟩ (ok y i score)

theorem clear_iff_scored :
    Clear hh K e S f A ↔ Scored hh K e S f A (fun _ ↦ Review) := by
  constructor
  · intro clear z k pos b
    refine (clear z k pos b).mono fun x ok y i score ↦ ?_
    exact (clear_derived_iff_review _ (f z) k (x,y) (fun _ ↦ b) (A z (Derived.tags x))).mp
      (ok y score.1) i score
  · intro review z k pos b
    refine (review z k pos b).mono fun x ok y _ ↦ ?_
    exact (clear_derived_iff_review _ (f z) k (x,y) (fun _ ↦ b) (A z (Derived.tags x))).mpr
      (ok y)

theorem Scored.clear (h : Scored hh K e S f A test)
    (use : ∀ z g qs k i, EntryLog g qs → BeePred g k qs → Checkpoint qs (i.val+1) →
      test z g qs k i → Review g qs k i) : Clear hh K e S f A :=
  clear_iff_scored.mpr (h.mono use)

theorem Clear.of_delivery
    (h : Scored hh K e S f A (fun _ g qs _ i ↦ Delivery g qs i)) :
    Clear hh K e S f A :=
  h.clear fun _ _ _ _ _ log _ point policy ↦ policy.review log.toActual point

theorem Clear.of_selective
    (h : Scored hh K e S f A (fun _ g qs _ i ↦ Selective g qs i)) :
    Clear hh K e S f A :=
  h.clear fun _ _ _ _ _ log _ point policy ↦ policy.review log point

theorem Clear.of_schedule
    (h : Scored hh K e S f A (fun _ g qs _ i ↦ Schedule g qs i)) :
    Clear hh K e S f A :=
  h.clear fun _ _ _ _ _ log _ point policy ↦ (policy.selective log).review log point

theorem Clear.remaining_zero (ok : Clear hh K e S f A) (z k : Nat) (pos : 1 ≤ k) :
    remaining hh K e S f A z k = 0 := by
  change Residual.missed _ _ _ _ _ _ _ _ true - Residual.missed _ _ _ _ _ _ _ _ false = 0
  rw [Residual.missed_eq_zero _ _ _ _ _ _ _ _ true (ok z k pos true),
    Residual.missed_eq_zero _ _ _ _ _ _ _ _ false (ok z k pos false), sub_self]

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
