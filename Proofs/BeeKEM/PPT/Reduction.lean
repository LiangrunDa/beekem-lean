module

public import Proofs.BeeKEM.PPT.Listed
public import Proofs.BeeKEM.PPT.Row
public import Proofs.BeeKEM.PPT.View

@[expose] public section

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

variable (pm : PolyBound m) (pq : PolyBound q)
include pm pq

theorem flex_covered
    (hk : KeySmall S (flexKey S T)) (se : CipherSmall S (flexCipher S T)) :
    UniformSmall (magnitude (fun z k ↦
      totalFlex (Varying.positive q) S (flexView S T (clipped q z k)) z k)) := by
  apply listed_flex (S := S) (U := flexView S T) pm pq (singleRow m q) (PolyBound.const 1)
    hk se
  rw [flex_zero]
  exact ⟨_, Negligible.zero, fun _ _ _ ↦ by simp [magnitude]⟩

theorem raw_covered
    (hk : KeySmall S (rawKey S q A)) (se : CipherSmall S (rawCipher S q A))
    (out : RootSmall S (rawRoot S q A)) :
    UniformSmall (magnitude (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q)
      S (rawView S q A (clipped q z k)) z k)) := by
  apply listed_raw (S := S) (B := rawView S q A) pm pq (singleRow m q) (PolyBound.const 1)
    hk se out
  rw [raw_zero]
  exact ⟨_, Negligible.zero, fun _ _ _ ↦ by simp [magnitude]⟩

variable (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)
include ph room small

theorem flex_security (only : ∀ z i ids, Redact.PublicOnly ((fix T i z) ids).value (q z+1))
    (hk : KeySmall S (flexKey S T)) (se : CipherSmall S (flexCipher S T)) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) pm pq ph small
  rw [Phase.Private.flex_eq]
  refine (flex_covered pm pq hk se).mono ?_
  intro z k pos
  simp only [magnitude, flex_equal (hh := Varying.positive q) S only z k pos, le_refl]

theorem raw_security (only : ∀ z i, Redact.PublicOnly (fix A i z) (q z+1))
    (hk : KeySmall S (rawKey S q A)) (se : CipherSmall S (rawCipher S q A))
    (out : RootSmall S (rawRoot S q A)) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) pm pq ph small
  rw [Phase.Private.raw_eq]
  refine (raw_covered pm pq hk se out).mono ?_
  intro z k pos
  simp only [magnitude, raw_equal (q := q) (hh := Varying.positive q) S only z k pos, le_refl]

end Proofs.BeeKEM.Security.PPT
