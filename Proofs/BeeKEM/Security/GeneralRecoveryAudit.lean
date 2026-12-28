module

public import Proofs.BeeKEM.Security.GeneralRecoveryTip
public import Proofs.BeeKEM.Security.GeneralRecoveryGap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open MeasureTheory IdealSecret SingleChallenge Timing Batch.Path

variable {P : Nat → Suite} {bits m q h : Nat → Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {test other : Check m q}

theorem Scored.positive (h : Scored hh K e S f A test)
    (use : ∀ z g qs k i, EntryLog g qs → BeePred g k qs → 0 < k →
      Checkpoint qs (i.val+1) → test z g qs k i → other z g qs k i) :
    Scored hh K e S f A other := by
  intro z k pos b
  refine (h z k pos b).mono fun x ok y i score ↦ ?_
  exact use z _ _ k i (entries_derived _ k (x,y) (fun _ ↦ b) (A z (Derived.tags x)) (f z))
    score.1.1 pos ⟨score.2.1, Nat.succ_pos _, score.2.2⟩ (ok y i score)

theorem clear_iff_combined_wallet : Clear hh K e S f A ↔
    Scored hh K e S f A (fun z g qs k _ ↦ (combined (q z) g qs).OutsideWallet qs k) := by
  constructor
  · intro ok z k pos b
    exact (ok z k pos b).mono fun x all y _ score ↦ clear_iff_combined.mp (all y score.1) score.1
  · intro ok
    exact ok.clear fun _ _ _ _ i log safe point wallet ↦
      (combined_iff_review log safe).mp wallet i point

theorem clear_iff_chosen : Clear hh K e S f A ↔
    Scored hh K e S f A (fun z g qs k _ ↦ Choose (q := q z) g qs (ParentReview g qs k)) := by
  rw [clear_iff_combined_wallet]
  exact ⟨fun h ↦ h.mono fun _ _ _ _ _ log safe _ ↦ (choose_iff log safe).mpr,
    fun h ↦ h.mono fun _ _ _ _ _ log safe _ ↦ (choose_iff log safe).mp⟩

theorem clear_iff_last : Clear hh K e S f A ↔
    Scored hh K e S f A (fun z g qs k _ ↦ LastReview (combined (q z) g qs) g qs k) := by
  rw [clear_iff_combined_wallet]
  exact ⟨fun h ↦ h.mono fun _ _ _ _ _ _ _ _ ↦ lastReview_of_wallet,
    fun h ↦ h.mono fun _ _ _ _ _ log safe _ ↦ (lastReview_iff log safe).mp⟩

theorem scored_tip_iff :
    Scored hh K e S f A (fun z g qs _ _ ↦ Scan.byTip (combined (q z) g qs) g qs = true) ↔
    Scored hh K e S f A (fun z g qs _ _ ↦ Choose (q := q z) g qs (Automatic g qs)) :=
  ⟨fun h ↦ h.positive fun _ _ _ _ _ log safe pos _ ↦
    (Scan.byTip_iff_automatic log safe pos).mp,
    fun h ↦ h.positive fun _ _ _ _ _ log safe pos _ ↦
      (Scan.byTip_iff_automatic log safe pos).mpr⟩

theorem Clear.of_automatic
    (h : Scored hh K e S f A (fun z g qs _ _ ↦ Choose (q := q z) g qs (Automatic g qs))) :
    Clear hh K e S f A :=
  clear_iff_combined_wallet.mpr
    (h.mono fun _ _ _ k _ log safe _ ok ↦ ok.uniform log k safe)

theorem Clear.of_tip
    (h : Scored hh K e S f A (fun z g qs _ _ ↦
      Scan.byTip (combined (q z) g qs) g qs = true)) :
    Clear hh K e S f A :=
  of_automatic (scored_tip_iff.mp h)

theorem Clear.of_later
    (h : Scored hh K e S f A (fun _ g qs _ i ↦ ReceivedLater g qs i)) :
    Clear hh K e S f A :=
  h.clear fun _ _ _ _ _ log safe _ later ↦ later.review log safe

theorem Clear.of_lastSeen_once
    (h : Scored hh K e S f A (fun _ g qs _ i ↦ LastSeen qs ∧
      ∀ x s, Query.compromise x s ∈ qs → RosterNeeds g qs i x → Once qs x)) :
    Clear hh K e S f A :=
  of_later (h.mono fun _ _ _ _ _ log _ point policy ↦
    policy.1.later point fun x s leak need ↦ .inl ((policy.2 x s leak need).joined_first log))

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
