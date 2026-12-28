module

public import Proofs.BeeKEM.Security.LinearPoolWide
public import Proofs.BeeKEM.Security.WideLinearFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Meter

open MeasureTheory IdealSecret Batch.Path Linear.Machine
open _root_.Proofs.BeeKEM.Security.Wave (Random PublicSide Observers OutputSecure batch publicSide)
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
    (m q h : Nat → Nat) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK) (A : Actors P bits m)

def rowDevices : Devices (rowPlans m q h hh e fill A) :=
  fun z k ↦ rowCode (hh z) (e z) (fill z) k (A z) (q z)

def rootDevices : FinalDevices (rootPlans m q h hh e fill A) :=
  fun z k ↦ rootCode (hh z) (e z) (fill z) k (A z) (q z)

abbrev work (m q h : Nat → Nat) := fun z ↦ bound (q z) (h z) (sizes m q h z)

variable {m q h hh e fill A} {unit : Nat → Nat}

theorem work_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (work m q h) :=
  bound_poly pq ph (sizes_poly pm pq ph)

theorem row_bounded (queries : ∀ z, Game.QueryBound (A z) (q z + 1)) :
    Bounded (rowDevices m q h hh e fill A) (work m q h) :=
  fun z k _ ↦ row_limit (hh z) (e z) (fill z) k (A z) (queries z)

theorem root_bounded (queries : ∀ z, Game.QueryBound (A z) (q z + 1)) :
    FinalBounded (rootDevices m q h hh e fill A) (work m q h) :=
  fun z k _ ↦ root_limit (hh z) (e z) (fill z) k (A z) (queries z)

theorem cost (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pu : PolyBound unit) (queries : ∀ z, Game.QueryBound (A z) (q z + 1)) :
    TimedH (rowDevices m q h hh e fill A) unit ∧ TimedE (rowDevices m q h hh e fill A) unit ∧
      TimedO (rootDevices m q h hh e fill A) unit := by
  have pn := sizes_poly pm pq ph
  have pp := work_poly pm pq ph
  obtain ⟨a, b⟩ := timed ph pn pp pu (row_bounded (hh := hh) (e := e) (fill := fill) queries)
  exact ⟨a, b, timed_out ph pn pp pu (root_bounded queries)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {S : ∀ z, Sources (P z) Unit} {ε : Nat → ℝ≥0∞}
    {cert : Certificate P (Randomness P bits m q h) bits h (sizes m q h) (budget q)}
    {finalCert : FinalCertificate P (Randomness P bits m q h) bits h (sizes m q h) (budget q)}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Batch.NikePrograms P (Random P (Randomness P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Batch.SePrograms P (Random P (Randomness P bits m q h) bits h (sizes m q h)) → Prop}
    {fastO : Observers P bits (PublicSide P (Randomness P bits m q h) h (sizes m q h)) → Prop}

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
    (c : Covers cert finalCert unit fastH fastE fastO) (pu : PolyBound unit)
    (valid : cert _ (rowDevices m q h hh e fill A))
    (term : finalCert _ (rootDevices m q h hh e fill A)) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  have pp := work_poly pm pq ph
  obtain ⟨a, b, g⟩ := c.permitted (pq.add (PolyBound.const 1)) ph
    (sizes_poly pm pq ph) pp pp pu valid term (row_bounded queries) (root_bounded queries)
  exact linear_main v pm pq ph fixed small queries scope lengths nike enc output a b g

end Proofs.BeeKEM.Security.Live.Wide.Meter
