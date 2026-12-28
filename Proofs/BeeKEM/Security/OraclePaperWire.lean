module

public import Proofs.BeeKEM.Security.OraclePaperCodecLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.Paper

open MeasureTheory IdealSecret
open scoped ENNReal
open Cost (Tick)
open RandomBits (Program)
open Atomic (Key Cipher keyCost cipherCost)

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Batch.Path (Sources)
open RandomBits.Unary (Tests Efficient)

variable {P : Nat → Suite} {bits q : Nat → Nat} {S : Setup P bits}

structure Wire (S : Setup P bits) where
  encrypt : ∀ z, Bits (bits z) → Bits (bits z) → (P z).Coins → (P z).CT
  encode : ∀ z, (P z).SK → Tick (Bits (bits z))
  written : ∀ z m, (encode z m).value = S.e z m
  agrees : ∀ z k m c, encrypt z (S.key z k) (S.e z m) c = (P z).enc k m c

namespace Wire

variable (B : Wire S)

def Fast : Prop := ∃ p, PolyBound p ∧ ∀ z m, (B.encode z m).steps ≤ p z

def format (z : Nat) : Codec (P z) (bits z) where
  write := S.e z
  parse := S.decode z
  key := S.key z
  enc := B.encrypt z
  round := S.parse z
  agrees := B.agrees z
  readCost := S.inverseSteps z
  writeCost m := (B.encode z m).steps

abbrev family (z : Nat) := (B.format z).wire

def shared (p : Tests fun z ↦ Key (P z)) : Tests fun z ↦ HK (B.family z) 2 1 :=
  fun z ↦ enroll (encodeProgram (B.format z).shared (p z))

def cipher (p : Tests fun z ↦ Cipher (P z)) : Tests fun z ↦ IND (B.family z) 1 1 :=
  fun z ↦ Paper.encrypt (encodeProgram (B.format z).encrypted (p z))

theorem read_reply (z : Nat) (a : Key (P z)) (x : OneKey.Meter.Input (B.family z)) :
    (B.format z).shared a x =
      let k := (S.keys z).run x.tested
      let v := a ⟨x.focus,x.recipient,k.value⟩
      ⟨v.value,v.steps+k.steps+3⟩ := rfl

theorem write_messages (z : Nat) (a : Cipher (P z)) :
    (B.format z).encrypted a =
      match a.value with
      | .stop b => ⟨.stop b,a.steps+1⟩
      | .ask l r f =>
        let x := B.encode z l
        let y := B.encode z r
        ⟨.ask x.value y.value f,a.steps+x.steps+y.steps+3⟩ := by
  unfold Codec.encrypted
  cases a.value with
  | stop => rfl
  | ask l r f => simp only [B.written]; rfl

theorem shared_fast (reveal : Bool) (ok : S.Fast)
    {p : Tests fun z ↦ Key (P z)} (act : Efficient (fun _ ↦ keyCost) p) :
    Efficient (fun _ ↦ price (registered reveal)) (B.shared p) := by
  apply efficient_hk
  obtain ⟨b,pb,fee⟩ := act
  obtain ⟨u,pu,cost⟩ := ok.keys.cost
  refine ⟨_,(pb.add (pu.add (PolyBound.const 3))).add (PolyBound.const 1),fun z ↦ ?_⟩
  exact encode_within (fun x _ h ↦ (B.format z).shared_cost (cost z) x h) (fee z)

theorem cipher_fast (ok : B.Fast)
    {p : Tests fun z ↦ Cipher (P z)}
    (act : Efficient (fun z ↦ cipherCost (Atomic.length P bits z)) p) :
    Efficient (fun z ↦ price (admissible (Atomic.length B.family bits z))) (B.cipher p) := by
  apply efficient_cpa
  obtain ⟨b,pb,fee⟩ := act
  obtain ⟨u,pu,cost⟩ := ok
  refine ⟨_,(pb.add (((PolyBound.const 2).mul pu).add (PolyBound.const 3))).add
    (PolyBound.const 1),fun z ↦ ?_⟩
  exact encode_within (fun x _ h ↦ (B.format z).encrypted_cost (cost z) x h) (fee z)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).SK]

noncomputable def source (z : Nat) : Sources (B.family z) Unit :=
  letI : Countable (P z).SK := (S.e z).injective.countable
  (B.format z).supply (S.S z)

variable [∀ z, MeasurableSingletonClass (P z).DK]

theorem shared_adv [∀ z, Countable (P z).PK] [∀ z, MeasurableSingletonClass (P z).PK]
    (p : Tests fun z ↦ Key (P z)) (z : Nat) :
    2 * advantage (B.shared p z) hkAnswer
        (kgLaw (B.source z).pairs (B.source z).keys 2 1) =
      RandomBits.keyGap (S.S z).pairs (S.S z).keys (p z) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : IsProbabilityMeasure (B.source z).pairs := (B.source z).pairs_prob
  have : IsProbabilityMeasure (B.source z).keys := (B.source z).keys_prob
  have : IsProbabilityMeasure (kgLaw (B.source z).pairs (B.source z).keys 2 1) :=
    kg_prob (P := B.family z) _ _
  refine (twice _ _ _ (Set.to_countable _).measurableSet).trans ?_
  refine (hk_gap (P := B.family z) (B.source z).pairs (B.source z).keys
    (encodeProgram (B.format z).shared (p z))).trans ?_
  exact (B.format z).shared_gap (S.S z) (S.uniformKey z) (p z)

theorem cipher_adv [∀ z, Countable (P z).Coins] [∀ z, MeasurableSingletonClass (P z).Coins]
    (p : Tests fun z ↦ Cipher (P z)) (z : Nat) :
    2 * advantage (B.cipher p z) cpaAnswer
        (encLaw (P := B.family z) (B.source z).keys (B.source z).coins 1 1) =
      RandomBits.cipherGap (S.S z).keys (S.S z).coins (p z) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : IsProbabilityMeasure (B.source z).keys := (B.source z).keys_prob
  have : IsProbabilityMeasure (B.source z).coins := (B.source z).coins_prob
  have : IsProbabilityMeasure (encLaw (P := B.family z) (B.source z).keys (B.source z).coins 1 1) :=
    enc_prob (P := B.family z) _ _
  refine (twice _ _ _ (Set.to_countable _).measurableSet).trans ?_
  refine (cpa_gap (P := B.family z) (B.source z).keys (B.source z).coins
    (encodeProgram (B.format z).encrypted (p z))).trans ?_
  exact (B.format z).encrypted_gap (S.S z) (S.uniformKey z) (p z)

end Wire

end Proofs.BeeKEM.Security.Oracle.Paper
