module

public import Proofs.BeeKEM.Security.CommonAutoRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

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

variable (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)

include v pm pq ph

theorem OriginalGames.small (G : OriginalGames m q h L S e)
    {D : Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * budget q z)}
    (fit : G.Runs D)
    (align : ∀ z k, 1 ≤ k → ∀ j b, (D z k j b).Aligned)
    (same : ∀ z k, 1 ≤ k → ∀ j b, (D z k j b).encode = e z) :
    Direct.Small D (Plain.inputs m q h S bits) := by
  let _ : ∀ z, Countable (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ Select.raw_count
  let _ : ∀ z, MeasurableSingletonClass
      (Raw.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ Select.raw_meas
  exact Direct.of_secure D (Plain.inputs m q h S bits)
    (fastH := Oracle.OneKey.Permitted G.fastH) (fastE := Oracle.Single.Permitted G.fastE)
    (sizes_poly pm pq ph) G.lengths G.independent align same
    (Oracle.OneKey.from_single _ (K := K) (fun z ↦ (v z).pair) G.nike)
    (Oracle.Single.from_single _ G.se) G.output
    (Oracle.OneKey.permitted (sizes_poly pm pq ph) (Direct.oneKey_fit _) fit.keys)
    (Oracle.Single.permitted (sizes_poly pm pq ph) (Direct.single_fit _) fit.cipher) fit.root

theorem DerivedGames.small {enc : ∀ z, (P z).DK → Bits (bits z)}
    (G : DerivedGames m q h S enc)
    {D : Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (fun z ↦ L z * budget q z)}
    (fit : G.Runs D) :
    Flex.Small D (Plain.inputs m q h S bits) := by
  let _ : ∀ z, Countable (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ Select.flex_count
  let _ : ∀ z, MeasurableSingletonClass
      (Flex.Random P (Plain.Tapes P bits m q h) bits h (sizes m q h) z) :=
    fun _ ↦ Select.flex_meas
  exact Flex.of_secure D (Plain.inputs m q h S bits)
    (fastH := Oracle.OneKey.Permitted G.fastH) (fastE := Oracle.Single.Permitted G.fastE)
    (sizes_poly pm pq ph) G.lengths G.independent
    (Oracle.OneKey.from_single _ (K := K) (fun z ↦ (v z).pair) G.nike)
    (Oracle.Single.from_single _ G.se)
    (Oracle.OneKey.permitted ((sizes_poly pm pq ph).add (PolyBound.const 1))
      (flex_oneKey_fit _) fit.keys)
    (Oracle.Single.permitted (sizes_poly pm pq ph) (flex_single_fit _) fit.cipher)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
