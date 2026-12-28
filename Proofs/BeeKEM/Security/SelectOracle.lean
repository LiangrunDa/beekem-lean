module

public import Proofs.BeeKEM.Security.SelectMain
public import Proofs.BeeKEM.Security.OracleFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h L : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {F : Strategies m q L} {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

section Counting

variable {T : Suite} {W : Type} {b d N : Nat} [Countable W]
    [Countable T.PK] [Countable T.SK] [Countable T.DK] [Countable T.Coins]

theorem raw_count : Countable (Raw.Private T W b d N) := inferInstance
theorem flex_count : Countable (Flex.Private T W b d N) := inferInstance

end Counting

section Singletons

variable {T : Suite} {W : Type} {b d N : Nat} [MeasurableSpace W] [MeasurableSpace T.PK]
    [MeasurableSpace T.SK] [MeasurableSpace T.DK] [MeasurableSpace T.Coins]
    [MeasurableSingletonClass W] [MeasurableSingletonClass T.PK] [MeasurableSingletonClass T.SK]
    [MeasurableSingletonClass T.DK] [MeasurableSingletonClass T.Coins]

theorem raw_meas : MeasurableSingletonClass (Raw.Private T W b d N) := inferInstance
theorem flex_meas : MeasurableSingletonClass (Flex.Private T W b d N) := inferInstance

end Singletons

section OriginalOutput

variable {A : Actors P bits m}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.KeyPrograms P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.CipherPrograms P (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastO : _root_.Proofs.BeeKEM.Security.Wave.Observers P bits
      (Raw.PublicSide P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem raw_oracle (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z, Game.QueryBound (A z) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k → Original (F z k) (hh z) (K z) (e z) (S z) (A z) k)
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.keyGame (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.KeyAllowed a))
    (se : Averaging.Secure (Oracle.cipherGame (Raw.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.CipherAllowed len a))
    (output : _root_.Proofs.BeeKEM.Security.Wave.OutputSecure (fun z ↦ (S z).root) e
      (fun z ↦ Raw.publicSide (Plain.inputs m q h S bits z) (bits z) (h z) (sizes m q h z)
        (budget q z * L z * budget q z)) fastO)
    (allowedH : fastH (Oracle.keyPrograms (RawGroups.left (rawPlans F hh e fill A pad))))
    (allowedE : fastE (Oracle.cipherPrograms (RawGroups.right (rawPlans F hh e fill A pad))))
    (allowedO : fastO (RawGroups.terminal (rawPlans F hh e fill A pad))) :
    UniformSmall (advantage m q h hh K e S A) ∧ Reliable m q h hh K e S A := by
  let _ : ∀ z, Countable (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ raw_count
  let _ : ∀ z, MeasurableSingletonClass
      (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ raw_meas
  exact raw_main (fastH := fun p ↦ fastH (Oracle.keyPrograms p))
    (fastE := fun p ↦ fastE (Oracle.cipherPrograms p))
    v pm pq ph pl fixed small limit room scope independent lengths
    (Oracle.from_keys _ nike) (Oracle.from_ciphers _ se) output allowedH allowedE allowedO

end OriginalOutput

section DerivedOutput

variable {A : Derived.Actors P bits m q} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    {len : ∀ z, (P z).SK → Nat}
    {fastH : Oracle.KeyPrograms P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}
    {fastE : Oracle.CipherPrograms P (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h)) → Prop}

theorem flex_oracle (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pl : PolyBound L) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (limit : ∀ z t, Game.QueryBound (A z t) (q z + 1))
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (scope : ∀ z k, 1 ≤ k →
      Scope (F z k) (hh z) (K z) (e z) (Derived.transform (enc z) (decode z)) (S z) (A z) k)
    (uniformKey : ∀ z, MeasurePreserving (enc z) (S z).keys (uniform (bits z)))
    (independent : ∀ z, (S z).root = ((S z).pairs.map Prod.fst).prod (S z).pairs)
    (lengths : ∀ z x y, len z x = len z y)
    (nike : Averaging.Secure (Oracle.keyGame (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastH a ∧ Oracle.KeyAllowed a))
    (se : Averaging.Secure (Oracle.cipherGame (Flex.batch (Plain.inputs m q h S bits) bits h (sizes m q h) len))
      (fun a ↦ fastE a ∧ Oracle.CipherAllowed len a))
    (allowedH : fastH (Oracle.keyPrograms (FlexGroups.left (flexPlans F hh enc fill A pad))))
    (allowedE : fastE (Oracle.cipherPrograms (FlexGroups.right (flexPlans F hh enc fill A pad)))) :
    UniformSmall (Derived.advantage m q h hh K e S A enc decode) ∧
      Derived.Reliable m q h hh K e S A enc decode := by
  let _ : ∀ z, Countable (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ flex_count
  let _ : ∀ z, MeasurableSingletonClass
      (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ flex_meas
  exact flex_main (fastH := fun p ↦ fastH (Oracle.keyPrograms p))
    (fastE := fun p ↦ fastE (Oracle.cipherPrograms p))
    parse v pm pq ph pl fixed small limit room scope uniformKey independent lengths
    (Oracle.from_keys _ nike) (Oracle.from_ciphers _ se) allowedH allowedE

end DerivedOutput

end Proofs.BeeKEM.Security.Live.Wide.Select
