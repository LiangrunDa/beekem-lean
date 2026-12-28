module

public import Proofs.BeeKEM.PPT.Games

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret
open Live Live.Wide Live.Wide.Select Levels Levels.Family
open Phase.Private Phase.Private.Window
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle.RandomBits (clipped)
open Residual (magnitude)

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
variable {L w : Nat → Nat}

section
variable (H : Book m q L w) (S : Setup P bits)
    (U : Nat → Tagged P bits m q σ r) (B : Nat → Phase.Private.Original P bits m σ r)

def listedFlex :=
  flexDevices (D := H.flexBranch (Varying.positive q) S U false)
    (menu q U) (H.flexCode (Varying.positive q) S U false)

def listedRaw :=
  rawDevices (D := H.rawBranch (Varying.positive q) S B false)
    (menu q B) (H.rawCode (Varying.positive q) S B false)
end

theorem flex_branch (w : Nat → Nat) (D : Nat → Phase.Randomize.Derived P bits m q h L) (b : Bool) :
    Phase.Randomize.flex w (fun i _ ↦ D i b) b = Phase.Randomize.flex w D b := rfl

theorem raw_branch (w : Nat → Nat) (D : Nat → Phase.Randomize.Original P bits m q h L) (b : Bool) :
    Phase.Randomize.raw w (fun i _ ↦ D i b) b = Phase.Randomize.raw w D b := rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

open Phase.Learning.BatchFit.Prune.Filtered.Direct (cuts)

variable (pm : PolyBound m) (pq : PolyBound q)
variable {U : Nat → Tagged P bits m q σ r} {B : Nat → Phase.Private.Original P bits m σ r}
    (H : Book m q L w) (pL : PolyBound L)
include pm pq pL
open Oracle Oracle.RandomBits

theorem listed_flex
    (hk : KeySmall S (Unary.translate (fun z ↦ Unary.key (P z)) (Unary.keyGen S.T)
      (Unary.rangePos q) (RandomBits.Tagged.shared S.T (listedFlex H S U))))
    (se : CipherSmall S (Unary.translate (fun z ↦ Unary.cipher (Atomic.length P bits z)) (Unary.cipherGen S.T)
      (Unary.rangePos q) (RandomBits.Tagged.encrypted S.T (listedFlex H S U))))
    (left : UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun z ↦ Derived.transform (S.enc z) (S.decode z)) r (fun a ↦ flexPlayer (U a))))) :
    UniformSmall (magnitude (fun z k ↦
      totalFlex (Varying.positive q) S (U (clipped q z k)) z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable : Oracle.RandomBits.Tagged.Stable (Issued (listedFlex H S U)) (clipped q) :=
    H.flex_directory (Varying.positive q) S (U) (fun _ ↦ 1) false
  obtain ⟨G, fit⟩ := flex_games (S := S) pq (listedFlex H S U) (stable .same) hk se
  have eq : Phase.Randomize.flex (count r)
      (H.flexBranch (Varying.positive q) S (U) false) false =
      Phase.Randomize.flex (count r) (H.flexTests (Varying.positive q) S (U)) false :=
    flex_branch _ _ _
  rw [eq] at fit
  have bound := Phase.Randomize.flex_small
    (D := H.flexTests (Varying.positive q) S (U)) (w := count r)
    S.consistent pm pq (Varying.poly_height pq) G false fit
  have close := Common.scale pq (Varying.poly_height pq) pL bound
    (H.flex_account (Varying.positive q) S (U) fun _ ↦ Nat.lt_succ_self _)
  exact close.transfer left

theorem listed_raw
    (hk : KeySmall S (Unary.translate (fun z ↦ Unary.key (P z)) (Unary.keyGen S.T)
      (Unary.rangePos q) (RandomBits.Original.shared S.T (listedRaw H S B))))
    (se : CipherSmall S (Unary.translate (fun z ↦ Unary.cipher (Atomic.length P bits z)) (Unary.cipherGen S.T)
      (Unary.rangePos q) (RandomBits.Original.encrypted S.T (listedRaw H S B))))
    (out : RootSmall S (Unary.translate (fun z ↦ Unary.output (S.e z)) (Unary.outputGen S.T bits)
      (Unary.rangePos q) (RandomBits.Original.exposed S.T (listedRaw H S B))))
    (left : UniformSmall (magnitude (H.residual (Varying.positive q) S
      (fun _ ↦ Data.unchanged) r (fun a j z _ ↦ rawPlayer q (B a) j z)))) :
    UniformSmall (magnitude (fun z k ↦ totalRaw m q (Varying.height q) (Varying.positive q)
      S (B (clipped q z k)) z k)) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  have stable : Oracle.RandomBits.Original.Stable (Issued (listedRaw H S B)) (clipped q) :=
    H.raw_directory (Varying.positive q) S (B) (fun _ ↦ 1) false
  obtain ⟨G, fit⟩ := raw_games (S := S) pq (listedRaw H S B) (stable .same) hk se out
  have eq : Phase.Randomize.raw (count r)
      (H.rawBranch (Varying.positive q) S (B) false) false =
      Phase.Randomize.raw (count r) (H.rawTests (Varying.positive q) S (B)) false :=
    raw_branch _ _ _
  rw [eq] at fit
  have shape : Phase.Randomize.Aligned (H.rawTests (Varying.positive q) S (B)) S.e := by
    intro j c z k l x
    exact Phase.ByKey.raw_shape (cuts q) (H.choices P bits (Varying.height q) j)
      (Varying.positive q) S.e S.fill S.pad (rawPlayer q (B (clipped q z k)) j) c z k l x
  have bound := Phase.Randomize.raw_small (w := count r)
    S.consistent pm pq (Varying.poly_height pq) G shape false fit
  have close := Common.scale pq (Varying.poly_height pq) pL bound
    (H.raw_account (Varying.positive q) S (B) fun _ ↦ Nat.lt_succ_self _)
  exact close.transfer left

end Proofs.BeeKEM.Security.PPT
