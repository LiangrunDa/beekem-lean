module

public import Proofs.BeeKEM.Security.LotteryProfilesSound
public import Proofs.BeeKEM.Security.PinsLimit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k L d M : Nat}

variable (F : Profiles m q L) (d : Nat)

variable (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat)

def Fits (b : Bool) : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let D := generate m q h hh K e
    let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ b) (x,y))
    clear q k t = true → ∀ i : Slot q, Screen.Accept k i.val t → ∃ a, Accepts F d k i t a

theorem fits_iff (b : Bool) :
    Fits (individual m q) d hh K e f S A k b ↔ Pins.Small hh K e f S A k d b := by
  have point (t : Transcript (User m)) (ok : clear q k t = true) :
      (∀ i : Slot q, Screen.Accept k i.val t → ∃ a, Accepts (individual m q) d k i t a) ↔
      ∀ i : Slot q, Screen.Accept k i.val t → (Pins.positions k i t).card ≤ d := by
    have h := test_iff (individual m q) d k t
    rw [identity_test] at h
    change ((clear q k t && sparse d k (Pins.positions k) t) = true ↔ _) at h
    simp only [Bool.and_eq_true, ok, true_and, sparse_iff] at h
    exact h.symm
  constructor
  · intro fit
    exact fit.mono fun x hx y ok ↦ (point _ ok).mp (hx y ok)
  · intro few
    exact few.mono fun x hx y ok ↦ (point _ ok).mpr (hx y ok)

theorem gap_eq (fit : ∀ b, Fits F d hh K e f S A k b) :
    Residual.gap (design F d k).ok hh K e f S A k =
      Residual.gap (clear q k) hh K e f S A k := by
  refine gap_congr hh K e f S A k fun b ↦ (fit b).mono fun x hx y ↦ ?_
  intro D t _
  apply Bool.eq_iff_iff.mpr
  rw [show (design F d k).ok = test F d k from rfl,test_iff]
  exact ⟨And.left,fun ok ↦ ⟨ok,hx y ok⟩⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing
