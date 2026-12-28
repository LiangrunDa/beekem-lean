module

public import Proofs.BeeKEM.Security.GeneralTimingDuties
public import Proofs.BeeKEM.Security.GeneralRecoveryAudit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open MeasureTheory IdealSecret SingleChallenge Timing Batch.Path

variable {P : Nat → Suite} {bits m q h : Nat → Nat}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

theorem clear_iff_duties : Clear hh K e S f A ↔
    Scored hh K e S f A (fun _ ↦ Timing.Duties) := by
  constructor
  · intro ok z k pos b
    refine (ok z k pos b).mono fun x all y i score ↦ ?_
    exact (Lottery.clear_iff_duties
      (real_log_derived _ k (x,y) (fun _ ↦ b) (A z (Derived.tags x)) (f z)) pos).mp
        (all y score.1) i score
  · intro ok z k pos b
    refine (ok z k pos b).mono fun x all y _ ↦ ?_
    exact (Lottery.clear_iff_duties
      (real_log_derived _ k (x,y) (fun _ ↦ b) (A z (Derived.tags x)) (f z)) pos).mpr (all y)

theorem clear_iff_three : Clear hh K e S f A ↔
    Scored hh K e S f A (fun _ g qs _ i ↦ HasRotation g qs i) ∧
    Scored hh K e S f A (fun _ ↦ OnReentry) ∧
    Scored hh K e S f A (fun _ ↦ OnOldUse) := by
  rw [clear_iff_duties]
  constructor
  · intro ok
    exact ⟨ok.mono fun _ _ _ _ _ _ _ _ h ↦ h.first,
      ok.mono fun _ _ _ _ _ _ _ _ h ↦ h.reentry,
      ok.mono fun _ _ _ _ _ _ _ _ h ↦ h.old⟩
  · rintro ⟨first, reentry, old⟩ z k pos b
    refine ((first z k pos b).and ((reentry z k pos b).and (old z k pos b))).mono ?_
    exact fun _ ok y i score ↦ ⟨ok.1 y i score, ok.2.1 y i score, ok.2.2 y i score⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
