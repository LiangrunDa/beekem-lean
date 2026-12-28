module

public import Proofs.BeeKEM.Security.CommonRouteCensusFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Nat → Type} {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L M B : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

open Residual

variable [∀ z, Countable (X z)]
    {R : Routes P X m q h} {J : Meter.Designs X m q L M}
    {p : Rules m} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)} {ε : Nat → ℝ≥0∞}

section OriginalOutput

variable {pick : Meter.Originals P X m q h L}

variable {A : Actors P bits m}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.OneKey.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.Single.Programs P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits
      (Raw.PublicSide P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem raw_one (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1)) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Approved R J p S (fun z _ ↦ A z))
    (choose : ∀ z k, 1 ≤ k → ∀ r, RawMatch (R z k) (branch (J z k) r) (K z) (pick z k r))
    (rare : UniformSmall (magnitude (risk R J p hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ A z))))
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.OneKey.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a))
    (se : Averaging.Secure (Oracle.Single.game (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a))
    (output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
        (L z * budget q z)) fastO)
    (allowedH : fastH (Oracle.OneKey.programs
      (Direct.left (Meter.rawSeries J pick hh e fill pad A)) (sizes m q h)))
    (allowedE : fastE (Oracle.Single.programs
      (Direct.right (Meter.rawSeries J pick hh e fill pad A)) (sizes m q h)))
    (allowedO : fastO (Direct.terminal
      (Meter.rawSeries J pick hh e fill pad A)))
    (permittedH : fastH (Oracle.OneKey.programs
      (Direct.left (rawPlans J p pick hh e fill pad A)) (sizes m q h)))
    (permittedE : fastE (Oracle.Single.programs
      (Direct.right (rawPlans J p pick hh e fill pad A)) (sizes m q h)))
    (permittedO : fastO (Direct.terminal
      (rawPlans J p pick hh e fill pad A))) :
    UniformSmall (advantage m q h hh K e S A) ∧
      Reliable m q h hh K e S A := by
  let _ : ∀ z, Countable (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ raw_count
  let _ : ∀ z, MeasurableSingletonClass
      (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ raw_meas
  have tests := Direct.of_secure (rawPlans J p pick hh e fill pad A) (Plain.inputs m q h S bits)
    (fastH := Oracle.OneKey.Permitted fastH) (fastE := Oracle.Single.Permitted fastE)
    (sizes_poly pm pq ph) lengths independent
    (fun z k _ j b ↦ aligned (observe (J z k) (p z k) (finProdFinEquiv.symm j).1)
      (pick z k (finProdFinEquiv.symm j).1)
      (hh z) (e z) (fill z) k (Mass.track (A z)) (pad z) (finProdFinEquiv.symm j).2 b)
    (fun _ _ _ _ _ ↦ rfl)
    (Oracle.OneKey.from_single _ (K := K) (fun z ↦ (v z).pair) nike) (Oracle.Single.from_single _ se) output
    (Oracle.OneKey.permitted (sizes_poly pm pq ph) (Direct.oneKey_fit _) permittedH)
    (Oracle.Single.permitted (sizes_poly pm pq ph) (Direct.single_fit _) permittedE) permittedO
  have part := raw_part v pq ph pb positive size limit room ok choose rare tests
  have done := Route.raw_one v pm pq ph pb positive size fixed small limit room
    (fun z k hk ↦ ⟨(ok z k hk).1,(ok z k hk).2.reads⟩) choose independent lengths nike se output allowedH allowedE allowedO
  exact ⟨done.1.mpr part, done.2⟩

end OriginalOutput

section DerivedOutput

variable {pick : Meter.Tagged P X m q h L}

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.OneKey.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.Single.Programs P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem flex_one (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pb : PolyBound B) (positive : ∀ z, 0 < M z)
    (size : ∀ z, L z = M z * B z) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1)) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Approved R J p S A)
    (choose : ∀ z k, 1 ≤ k → ∀ r, FlexMatch (R z k) (branch (J z k) r) (K z) (pick z k r))
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (rare : UniformSmall (magnitude (risk R J p hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) A)))
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.OneKey.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.OneKey.Allowed a))
    (se : Averaging.Secure (Oracle.Single.game (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.Single.Allowed len a))
    (allowedH : fastH (Oracle.OneKey.programs
      (Flex.left (Meter.flexSeries J pick hh enc fill pad A)) (fun z ↦ sizes m q h z+1)))
    (allowedE : fastE (Oracle.Single.programs
      (Flex.right (Meter.flexSeries J pick hh enc fill pad A)) (sizes m q h)))
    (permittedH : fastH (Oracle.OneKey.programs
      (Flex.left (flexPlans J p pick hh enc fill pad A)) (fun z ↦ sizes m q h z+1)))
    (permittedE : fastE (Oracle.Single.programs
      (Flex.right (flexPlans J p pick hh enc fill pad A)) (sizes m q h))) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  let _ : ∀ z, Countable (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ flex_count
  let _ : ∀ z, MeasurableSingletonClass
      (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ flex_meas
  have tests := Flex.of_secure (flexPlans J p pick hh enc fill pad A) (Plain.inputs m q h S bits)
    (fastH := Oracle.OneKey.Permitted fastH) (fastE := Oracle.Single.Permitted fastE)
    (sizes_poly pm pq ph) lengths independent
    (Oracle.OneKey.from_single _ (K := K) (fun z ↦ (v z).pair) nike) (Oracle.Single.from_single _ se)
    (Oracle.OneKey.permitted ((sizes_poly pm pq ph).add (PolyBound.const 1))
      (flex_oneKey_fit _) permittedH)
    (Oracle.Single.permitted (sizes_poly pm pq ph) (flex_single_fit _) permittedE)
  have part := flex_part parse v pq ph pb positive size limit room ok choose uniformKey rare tests
  have done := Route.flex_one parse v pm pq ph pb positive size fixed small limit room
    (fun z k hk ↦ ⟨(ok z k hk).1,(ok z k hk).2.reads⟩) choose uniformKey independent lengths nike se allowedH allowedE
  exact ⟨done.1.mpr part, done.2⟩

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Census
