module

public import Proofs.BeeKEM.Security.WideScaling

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

open _root_.Proofs.BeeKEM.Security.Wave

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable (m q h : Nat → Nat) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)

variable {m q h hh K e S} {ε : Nat → ℝ≥0∞} {A : Actors P bits m}
    {fill : ∀ z, (P z).SK} {len : ∀ z, (P z).SK → Nat}
    {fastH : Batch.NikePrograms P (Random P (Randomness P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Batch.SePrograms P (Random P (Randomness P bits m q h) bits h (sizes m q h)) → Prop}
    {fastO : Observers P bits (PublicSide P (Randomness P bits m q h) h (sizes m q h)) → Prop}

theorem of_tests (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (scope : Scope m q h hh K e S A)
    (tests : Small (plans m q h hh e fill A) (inputs m q h S bits)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A :=
  ⟨confidential v pq ph queries scope tests, reliable v pm pq ph fixed small queries scope⟩

theorem main (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (scope : Scope m q h hh K e S A)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (batch (inputs m q h S bits) bits h (sizes m q h) len).nikeGame
      (fun a ↦ fastH a ∧ Batch.HKR.Admissible a))
    (enc : Averaging.Secure (batch (inputs m q h S bits) bits h (sizes m q h) len).encryptionGame
      (fun a ↦ fastE a ∧ Batch.CPA.Admissible len a))
    (output : OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ publicSide (inputs m q h S bits z) (h z) (sizes m q h z) (q z+1)) fastO)
    (allowedH : fastH (left (plans m q h hh e fill A)))
    (allowedE : fastE (right (plans m q h hh e fill A)))
    (allowedO : fastO (terminal (plans m q h hh e fill A))) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  have tests := of_secure (plans m q h hh e fill A) (inputs m q h S bits) (sizes_poly pm pq ph)
    lengths (fun _ _ _ _ ↦ rfl) nike enc output allowedH allowedE allowedO
  exact of_tests v pm pq ph fixed small queries scope tests

end Proofs.BeeKEM.Security.Live.Wide
