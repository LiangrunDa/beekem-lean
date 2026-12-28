module

public import Proofs.BeeKEM.PPT.Recover

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT

open MeasureTheory IdealSecret SingleChallenge
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Common.Route.Adaptive.Prefix.Auto (OriginalGames DerivedGames)
open Phase.Private Phase.Private.Window Oracle
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Learning.BatchFit.Prune.Filtered.Direct (cuts)
open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q h L r : Nat → Nat} {σ : Nat → Type}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {S : Setup P bits} {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    (pq : PolyBound q)
include pq

theorem flex_games
    {D : Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * Wide.budget q z)}
    (V : Flex.Machine.Devices D)
    (stable : ∀ z k, 1 ≤ k → D z k = D z (clipped q z k))
    (hk : KeySmall S (RandomBits.Unary.translate (fun z ↦ RandomBits.Unary.key (P z))
      (RandomBits.Unary.keyGen S.T) (RandomBits.Unary.rangePos q) (RandomBits.Tagged.shared S.T V)))
    (se : CipherSmall S (RandomBits.Unary.translate (fun z ↦ RandomBits.Unary.cipher (Atomic.length P bits z))
      (RandomBits.Unary.cipherGen S.T) (RandomBits.Unary.rangePos q) (RandomBits.Tagged.encrypted S.T V))) :
    ∃ G : DerivedGames m q h S.S S.enc, G.Runs (L := L) D := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine ⟨{
    len := Atomic.length P bits
    fastH := fun a ↦ a = (OneKey.programs (Flex.left D) (fun z ↦ sizes m q h z+1))
    fastE := fun a ↦ a = (Single.programs (Flex.right D) (sizes m q h))
    uniformKey := S.uniformKey
    independent := S.independent
    lengths := fun _ _ _ ↦ rfl
    nike := ?_
    se := ?_ }, ⟨rfl,rfl⟩⟩
  · rintro _ ⟨rfl,_⟩
    exact recover_key (S := S) (v := RandomBits.Tagged.shared S.T V) pq
      (fun z k pos ↦ RandomBits.Tagged.key_same V (stable z k pos)) hk
      (fun z k _ ↦ RandomBits.Tagged.key_bound V S.law S.independent (Atomic.length P bits) z k)
  · rintro _ ⟨rfl,_⟩
    exact recover_cipher (S := S) (v := RandomBits.Tagged.encrypted S.T V) pq
      (fun z k pos ↦ RandomBits.Tagged.cipher_same V (stable z k pos)) se
      (fun z k _ ↦ RandomBits.Tagged.cipher_bound V S.law S.independent (Atomic.length P bits) z k)

theorem raw_games
    {D : Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h)
      (fun z ↦ L z * Wide.budget q z)}
    (V : Compile.Original.Devices D)
    (stable : ∀ z k, 1 ≤ k → D z k = D z (clipped q z k))
    (hk : KeySmall S (RandomBits.Unary.translate (fun z ↦ RandomBits.Unary.key (P z))
      (RandomBits.Unary.keyGen S.T) (RandomBits.Unary.rangePos q) (RandomBits.Original.shared S.T V)))
    (se : CipherSmall S (RandomBits.Unary.translate (fun z ↦ RandomBits.Unary.cipher (Atomic.length P bits z))
      (RandomBits.Unary.cipherGen S.T) (RandomBits.Unary.rangePos q) (RandomBits.Original.encrypted S.T V)))
    (out : RootSmall S (RandomBits.Unary.translate (fun z ↦ RandomBits.Unary.output (S.e z))
      (RandomBits.Unary.outputGen S.T bits) (RandomBits.Unary.rangePos q) (RandomBits.Original.exposed S.T V))) :
    ∃ G : OriginalGames m q h L S.S S.e, G.Runs D := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  refine ⟨{
    len := Atomic.length P bits
    fastH := fun a ↦ a = (OneKey.programs (Direct.left D) (sizes m q h))
    fastE := fun a ↦ a = (Single.programs (Direct.right D) (sizes m q h))
    fastO := fun a ↦ a = Direct.terminal D
    independent := S.independent
    lengths := fun _ _ _ ↦ rfl
    nike := ?_
    se := ?_
    output := ?_ }, ⟨rfl,rfl,rfl⟩⟩
  · rintro _ ⟨rfl,_⟩
    exact recover_key (S := S) (v := RandomBits.Original.shared S.T V) pq
      (fun z k pos ↦ RandomBits.Original.key_same V (stable z k pos)) hk
      (fun z k _ ↦ RandomBits.Original.key_bound V S.law S.independent (Atomic.length P bits) z k)
  · rintro _ ⟨rfl,_⟩
    exact recover_cipher (S := S) (v := RandomBits.Original.encrypted S.T V) pq
      (fun z k pos ↦ RandomBits.Original.cipher_same V (stable z k pos)) se
      (fun z k _ ↦ RandomBits.Original.cipher_bound V S.law S.independent (Atomic.length P bits) z k)
  · rintro _ rfl
    exact recover_root (S := S) (v := RandomBits.Original.exposed S.T V) pq
      (fun z k pos ↦ RandomBits.Original.output_same V (stable z k pos)) out
      (fun z k _ ↦ RandomBits.Original.output_bound V S.law S.independent S.e z k)

end Proofs.BeeKEM.Security.PPT
