module

public import Proofs.BeeKEM.PPT.Listed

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

open Live.Wide.Select.Common Oracle Oracle.RandomBits

variable {L w Q : Nat → Nat}

def FlexGaps (S : Setup P bits) (q : Nat → Nat)
    {D : Flex.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
      (sizes m q (Varying.height q)) Q}
    (V : Flex.Machine.Devices D) : Prop :=
  KeySmall S (Unary.translate (fun z ↦ Unary.key (P z)) (Unary.keyGen S.T)
    (Unary.rangePos q) (RandomBits.Tagged.shared S.T V)) ∧
  CipherSmall S (Unary.translate (fun z ↦ Unary.cipher (Atomic.length P bits z)) (Unary.cipherGen S.T)
    (Unary.rangePos q) (RandomBits.Tagged.encrypted S.T V))

def RawGaps (S : Setup P bits) (q : Nat → Nat)
    {D : Direct.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
      (sizes m q (Varying.height q)) Q}
    (V : Compile.Original.Devices D) : Prop :=
  KeySmall S (Unary.translate (fun z ↦ Unary.key (P z)) (Unary.keyGen S.T)
    (Unary.rangePos q) (RandomBits.Original.shared S.T V)) ∧
  CipherSmall S (Unary.translate (fun z ↦ Unary.cipher (Atomic.length P bits z)) (Unary.cipherGen S.T)
    (Unary.rangePos q) (RandomBits.Original.encrypted S.T V)) ∧
  RootSmall S (Unary.translate (fun z ↦ Unary.output (S.e z)) (Unary.outputGen S.T bits)
    (Unary.rangePos q) (RandomBits.Original.exposed S.T V))

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (small : Negligible S.honestError)

section
variable (H : Book m q L w) (pL : PolyBound L)

include pm pq ph room small pL

theorem book_flex
    (exec : FlexGaps S q (listedFlex H S (fun _ ↦ T)))
    (left : UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun _ ↦ flexPlayer T)))) :
    FlexSecure hh S T := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply flex_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) pm pq ph small
  rw [Phase.Private.flex_eq]
  exact listed_flex (U := fun _ ↦ T) (S := S) pm pq H pL exec.1 exec.2 left

theorem book_raw
    (exec : RawGaps S q (listedRaw H S (fun _ ↦ A)))
    (left : UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun _ j z _ ↦ rawPlayer q A j z)))) :
    RawSecure hh S A q := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  apply raw_of_height hh (Varying.positive q) S room (fun _ ↦ Nat.le_succ _) pm pq ph small
  rw [Phase.Private.raw_eq]
  exact listed_raw (B := fun _ ↦ A) (S := S) pm pq H pL exec.1 exec.2.1 exec.2.2 left

end

theorem uniform_of_zero {f : Nat → Nat → ℝ} (eq : ∀ z k, 1 ≤ k → f z k = 0) :
    UniformSmall (magnitude f) :=
  ⟨_, Negligible.zero, fun z k hk ↦ by simp [magnitude,eq z k hk]⟩

end Proofs.BeeKEM.Security.PPT
