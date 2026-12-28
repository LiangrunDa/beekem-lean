import Proofs.BeeKEM.PPT.Core

namespace Proofs.BeeKEM.Security.PPT
open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Levels Levels.Family
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped)
open Residual (magnitude)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

example (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
    (fast : FlexFast T) (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1))
    (ready : PolyBound q → FlexFast T → FlexReady (flexView S T))
    (equal : (∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1)) → ∀ z k, 1 ≤ k →
      totalFlex (Varying.positive q) S (flexView S T (clipped q z k)) z k =
      totalFlex (Varying.positive q) S T z k)
    (none : (singleRow m q).residual (Varying.positive q) S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (fun a ↦ flexPlayer (flexView S T a)) = fun _ _ ↦ 0)
    (compiled : FlexReady (flexView S T) → Residual.Close
      (fun z k ↦ totalFlex (Varying.positive q) S (flexView S T (clipped q z k)) z k)
      ((singleRow m q).residual (Varying.positive q) S (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r
      (fun a ↦ flexPlayer (flexView S T a)))) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) pm pq ph small
  rw [Phase.Private.flex_eq]
  have close := compiled (ready pq fast)
  rw [none] at close
  refine (close.transfer ⟨_, Negligible.zero, fun _ _ _ ↦ by simp [magnitude]⟩).mono ?_
  intro z k hk
  simp only [magnitude, equal only z k hk, le_refl]

example (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)
    (fast : RawFast q A) (only : ∀ z i, Redact.PublicOnly (fix A i z) (q z+1))
    (ready : PolyBound q → RawFast q A → RawReady q (rawView S q A))
    (equal : (∀ z i, Redact.PublicOnly (fix A i z) (q z+1)) → ∀ z k, 1 ≤ k →
      totalRaw m q (Varying.height q) (Varying.positive q) S (rawView S q A (clipped q z k)) z k =
      totalRaw m q (Varying.height q) (Varying.positive q) S A z k)
    (none : (singleRow m q).residual (Varying.positive q) S (fun _ ↦ Data.unchanged) r
      (fun a j z _ ↦ rawPlayer q (rawView S q A a) j z) = fun _ _ ↦ 0)
    (compiled : RawReady q (rawView S q A) → Residual.Close
      (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q) S (rawView S q A (clipped q z k)) z k)
      ((singleRow m q).residual (Varying.positive q) S (fun _ ↦ Data.unchanged) r
      (fun a j z _ ↦ rawPlayer q (rawView S q A a) j z))) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) pm pq ph small
  rw [Phase.Private.raw_eq]
  have close := compiled (ready pq fast)
  rw [none] at close
  refine (close.transfer ⟨_, Negligible.zero, fun _ _ _ ↦ by simp [magnitude]⟩).mono ?_
  intro z k hk
  simp only [magnitude, equal only z k hk, le_refl]

end Proofs.BeeKEM.Security.PPT
