module

public import Proofs.BeeKEM.Security.OracleRoundTripLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Oracle.RandomBits

open MeasureTheory
open scoped ENNReal

open IdealSecret
open Cost (Tick)
open Live.Wide.Select.Lottery (Short)
open Live.Wide.Select.Lottery.AddressSampler (rank encode encode_value encode_steps finite finite_preserving)
open Live.Phase.Learning.Meter (Generator)

namespace RoundTrip

open Batch.Path (Sources)
open Live.Wide
open Live.Phase.Learning.Meter (Primitive)

variable {P : Suite} {n m q h : Nat}
variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit)
variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

noncomputable def difference (e : P.SK ↪ Bits n) : ℝ := Atomic.gap (joint S) (fail e)

theorem transfer (e : P.SK ↪ Bits n) :
    actualError S ≤ independentError S + ENNReal.ofReal (difference S e) := by
  have eq : difference S e = |(actualError S).toReal - (independentError S).toReal| := by
    rw [difference, Atomic.gap, Measure.real, Measure.real, ideal, real]
  have a : actualError S ≠ ⊤ := measure_ne_top _ _
  have b : independentError S ≠ ⊤ := measure_ne_top _ _
  have le : (actualError S).toReal ≤ (independentError S).toReal + difference S e := by
    rw [eq, add_comm, ← sub_le_iff_le_add]
    exact le_abs_self _
  calc
    _ = ENNReal.ofReal (actualError S).toReal := (ENNReal.ofReal_toReal a).symm
    _ ≤ _ := (ENNReal.ofReal_le_ofReal le).trans
      (ENNReal.ofReal_add_le.trans (add_le_add (ENNReal.ofReal_toReal b).le le_rfl))

theorem costed (e : P.SK ↪ Bits n) (G : Generator (Local P))
    (law : G.Law (S.pairs.prod S.coins)) :
    difference S e ≤ 2 * keyGap S.pairs S.keys (compile G (test e)) :=
  gap_bound G (test e) _ _ law fun b a x ↦ (a (OneKey.Meter.challenge b x)).value

section Families

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)} {T : Primitive P}

def auditor (T : Primitive P) (e : ∀ z, (P z).SK ↪ Bits (bits z)) :
    Programs (fun z ↦ Atomic.Key (P z)) :=
  programs (fun z ↦ (T.pairs z).both (T.coins z)) (fun z _ ↦ test (e z))

def includeTest (T : Primitive P) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (H : KeysClass P) :
    KeysClass P := fun a ↦ a = auditor T e ∨ H a

theorem timed (pb : PolyBound bits) (tape : T.Fast) :
    Fast (fun _ ↦ Atomic.keyCost) (auditor T e) :=
  fast _ (tape.pairs.both tape.coins)
    (((PolyBound.const 3).mul pb).add (PolyBound.const 8)) fun _ _ _ _ _ ↦ le_rfl

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}
variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {H : KeysClass P}

theorem small (pb : PolyBound bits) (tape : T.Fast) (law : T.Law S)
    (hk : HKR S (includeTest T e H)) :
    Negligible (fun z ↦ ENNReal.ofReal (difference (S z) (e z))) := by
  have u : UniformSmall (fun z _ ↦ ENNReal.ofReal (difference (S z) (e z))) :=
    Secure.bound hk (a := auditor T e) (Or.inl rfl) (timed pb tape) fun z _ _ ↦
      costed _ _ _ (Generator.law_both _ _ (law.pairs z) (law.coins z))
  exact u.schedule (fun _ ↦ 1) (fun _ ↦ le_rfl)

theorem actual_small (pb : PolyBound bits) (tape : T.Fast) (law : T.Law S)
    (hk : HKR S (includeTest T e H))
    (correct : Negligible (fun z ↦ independentError (S z))) :
    Negligible (fun z ↦ actualError (S z)) :=
  (correct.add (small pb tape law hk)).mono fun z ↦ transfer _ (e z)

end Families

end RoundTrip

end Proofs.BeeKEM.Security.Oracle.RandomBits
