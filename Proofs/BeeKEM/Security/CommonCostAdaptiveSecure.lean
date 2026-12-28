module

public import Proofs.BeeKEM.Security.CommonCostAdaptiveClass
public import Proofs.BeeKEM.Security.LotteryCostCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet.Class

open MeasureTheory IdealSecret Batch.Path
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Varying (height poly_height)
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {M : Nat} {σ : Nat → Type}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

def Raw (W : RawPermit P m q h L) (Y : RawPolicy P bits m σ)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (B : Actors P bits m) :=
  RawClass Y q B ∧ Witness W (fun _ _ ↦ ()) S (fun z _ ↦ B z)
    (fun z ↦ generate (m z) (q z) (h z) (hh z) (K z) (e z)) (fun _ ↦ Data.unchanged)

def Exported (W : FlexPermit P m q h L) (Y : FlexPolicy P bits m q σ)
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit) (enc : ∀ z, (P z).DK → Bits (bits z))
    (decode : ∀ z, Bits (bits z) → (P z).SK) (B : Derived.Actors P bits m q) :=
  FlexClass Y B ∧ Witness W (fun _ ↦ id) S B
    (fun z ↦ generate (m z) (q z) (h z) (hh z) (K z) (e z))
    (fun z ↦ Derived.transform (enc z) (decode z))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    (v : Dual.Consistent K S) (pq : PolyBound q) (pl : PolyBound L)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pq pl fixed small

theorem raw_main {W : RawPermit P m q h L} {Y : RawPolicy P bits m σ}
    (pm : PolyBound m) (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (games : RawGames W Y S len e) (base : Y.base e fill pad)
    (B : Actors P bits m) (eligible : Raw W Y hh K e S B) :
    UniformSmall (advantage m q h hh K e S B) ∧ Reliable m q h hh K e S B := by
  obtain ⟨⟨A,ok,rfl⟩,τ,F,d,admit,fast,reads,one⟩ := eligible
  exact raw_of_one (A := A) v pm pq ph pl fixed small room fast reads one
    (raw_tests games admit fast) base ok

theorem flex_main {W : FlexPermit P m q h L} {Y : FlexPolicy P bits m q σ}
    (pm : PolyBound m) (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : FlexGames W Y S len enc) (base : Y.base enc fill pad)
    (B : Derived.Actors P bits m q) (eligible : Exported W Y hh K e S enc decode B) :
    UniformSmall (Derived.advantage m q h hh K e S B enc decode) ∧
      Derived.Reliable m q h hh K e S B enc decode := by
  obtain ⟨⟨A,ok,rfl⟩,τ,F,d,admit,fast,reads,one⟩ := eligible
  exact flex_of_one (A := A) v pm pq ph pl fixed small room parse fast reads one
    (flex_tests games admit fast) base ok

theorem raw_secure {W : RawPermit P (fun _ ↦ M) q (height q) L}
    {Y : RawPolicy P bits (fun _ ↦ M) σ}
    (games : RawGames W Y S len e) (base : Y.base e fill pad) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    let allowed := Raw W Y (Varying.positive q) K e S
    D.experiment.Secure allowed ∧ ∀ B, allowed B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) :=
  Plain.secure_full (raw_main v pq pl fixed small (PolyBound.const M) (poly_height pq)
    (fun _ ↦ Nat.lt_succ_self _) games base)

theorem flex_secure {W : FlexPermit P (fun _ ↦ M) q (height q) L}
    {Y : FlexPolicy P bits (fun _ ↦ M) q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : FlexGames W Y S len enc) (base : Y.base enc fill pad) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let allowed := fun B ↦ Exported W Y (Varying.positive q) K e S enc decode (Derived.actors B)
    D.Secure allowed ∧ ∀ B, allowed B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) :=
  Derived.secure_full fun B ↦ flex_main v pq pl fixed small (PolyBound.const M)
    (poly_height pq) (fun _ ↦ Nat.lt_succ_self _) parse games base (Derived.actors B)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Meter.Sheet.Class
