module

public import Proofs.BeeKEM.Security.RawPlain
public import Proofs.BeeKEM.Security.PlainFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Plain.Meter

open MeasureTheory IdealSecret Batch.Path
open Raw.Machine (TimedH TimedE TimedO KeyFamily EncFamily OutFamily)
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
    (m q h : Nat → Nat) (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (fill : ∀ z, (P z).SK) (A : Actors P bits m) (pad : ∀ z, Bits (bits z))

def devices : Raw.Machine.Devices (plans m q h hh e fill A pad) :=
  fun z k ↦ code (hh z) (e z) (fill z) k (A z) (pad z)

abbrev work (m q h : Nat → Nat) := fun z ↦ bound (q z) (h z) (sizes m q h z)

variable {m q h hh e fill A pad} {unit : Nat → Nat}

theorem work_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) :
    PolyBound (work m q h) :=
  bound_poly pq ph (sizes_poly pm pq ph)

theorem bounded (queries : ∀ z, Game.QueryBound (A z) (q z + 1)) :
    Raw.Machine.Bounded (devices m q h hh e fill A pad) (work m q h) :=
  fun z k _ i ↦ limited (hh z) (e z) (fill z) k (A z) (pad z) i (queries z)

theorem cost (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pu : PolyBound unit) (queries : ∀ z, Game.QueryBound (A z) (q z + 1)) :
    TimedH (devices m q h hh e fill A pad) unit ∧
    TimedE (devices m q h hh e fill A pad) unit ∧
    TimedO (devices m q h hh e fill A pad) unit :=
  Raw.Machine.timed ph (sizes_poly pm pq ph) (work_poly pm pq ph) pu (bounded queries)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {K : ∀ z, Keys (P z)} {S : ∀ z, Sources (P z) Unit} {ε : Nat → ℝ≥0∞}
    {len : ∀ z, (P z).SK → Nat}
    {permitH : KeyFamily P (Tapes P bits m q h) bits h (sizes m q h) → Prop}
    {permitE : EncFamily P (Tapes P bits m q h) bits h (sizes m q h) → Prop}
    {permitO : OutFamily P (Tapes P bits m q h) bits h (sizes m q h) → Prop}

theorem of_programs (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pu : PolyBound unit)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (queries : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k → Scope (q := q z) (hh z) (K z) (e z) (S z) (A z) k)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (sec : Raw.Machine.SecurePrograms (inputs m q h S bits) h (sizes m q h) (budget q)
      unit len e permitH permitE permitO)
    (a : permitH (Raw.Machine.keyCode (devices m q h hh e fill A pad)))
    (b : permitE (Raw.Machine.encCode (devices m q h hh e fill A pad)))
    (c : permitO (Raw.Machine.outCode (devices m q h hh e fill A pad))) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  refine of_tests v pm pq ph fixed small queries room scope
    (Raw.Machine.of_programs (devices m q h hh e fill A pad) (inputs m q h S bits)
      ph (sizes_poly pm pq ph) (work_poly pm pq ph) pu (bounded queries) lengths independent
      ?_ ?_ sec a b c)
  · exact fun z k _ ↦ aligned (hh z) (e z) (fill z) k (A z) (pad z)
  · exact fun z k _ ↦ same (hh z) (e z) (fill z) k (A z) (pad z)

end Proofs.BeeKEM.Security.Live.Wide.Plain.Meter
