module

public import Proofs.BeeKEM.Security.LotteryCostSelector

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h d : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

open Residual

variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

open Meter.Actor (originals tagged originals_limit tagged_limit DerivedCode)

variable {σ : Nat → Type} {S : ∀ z, Sources (P z) Unit}
    {len : ∀ z, (P z).SK → Nat}

section Raw

variable {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}

theorem raw (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pd : Cover.Logarithmic d) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Cover.Few (q := q) hh K e S (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z) d)
    (games : RawGames (h := h) S len (program m q d) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (remaining (q := q) hh K e S
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
    Reliable m q h hh K e S (originals q A) := by
  have time := poly_log pd
  obtain ⟨a,b,o⟩ := RawPolicy.permits (program m q d) hh e fill A pad X pm pq ph
    (pool_short pm pq time) (program_poly pm pq time) (program_bound m q d) base actor
  exact Lottery.raw_iff v pm pq ph pd fixed small (originals_limit q A) room ok
    games.independent games.lengths games.nike games.se games.output a b o

end Raw

section Flex

variable {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pd : Cover.Logarithmic d) (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (ok : Cover.Few hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A) d)
    (games : FlexGames (h := h) S len (program m q d) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (remaining hh K e S
        (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A)))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  have time := poly_log pd
  obtain ⟨a,b⟩ := FlexPolicy.permits (program m q d) hh enc fill A pad X pm pq ph
    (pool_short pm pq time) (program_poly pm pq time) (program_bound m q d) base actor
  exact Lottery.flex_iff parse v pm pq ph pd fixed small (tagged_limit A) room games.uniformKey ok
    games.independent games.lengths games.nike games.se a b

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
