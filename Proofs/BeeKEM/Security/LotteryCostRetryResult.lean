module

public import Proofs.BeeKEM.Security.LotteryCostRetryRare

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {m q h a w : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

open Residual

variable {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK}
    {pad : ∀ z, Bits (bits z)}

open Meter.Actor (originals tagged originals_limit tagged_limit DerivedCode)

variable {σ : Nat → Type} {p : Nat → Nat} {S : ∀ z, Sources (P z) Unit}
    {len : ∀ z, (P z).SK → Nat}

variable {C : Meter.Menus m q w} {U : Catalogs C}

section Observed

variable (hh : ∀ z, 0 < h z) (fill : ∀ z, (P z).SK) (g : Audit.Honest.Maps P bits)
    (pad : ∀ z, Bits (bits z)) (A : DerivedCode P bits m q σ)
    (U : Catalogs C) (pos : ∀ z, 0 < a z) (S : ∀ z, Sources (P z) Unit)

noncomputable def actual : Amount :=
  fun z k ↦ Audit.Honest.shift hh fill g pad A S (fun _ ↦ .uncovered) z k +
    error hh fill g pad A U pos S z k

theorem actual_eq {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    (v : Dual.Consistent K S) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (go : ∀ z, Matches (g z) (e z) (f z)) :
    actual hh fill g pad A U pos S = part (drawsFor C pos) hh K e S f (tagged A) := by
  unfold actual
  rw [part_eq hh fill g pad A U pos S v room go,
    Audit.Honest.shift_eq hh fill g pad A S v room go]

end Observed

section Raw

variable {X : RawPolicy P bits m σ} {A : Meter.Actor.Original P bits m σ}

theorem raw_finite (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : Short w) (pa : PolyBound a) (pos : ∀ z, 0 < a z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Costed U p)
    (games : OriginalGames (h := h) S len (menus U pos) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    Timed hh fill (fun z ↦ plain (e z)) pad (Audit.original q A) U pos ∧
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (actual hh fill (fun z ↦ plain (e z)) pad (Audit.original q A) U pos S))) ∧
    Reliable m q h hh K e S (originals q A) := by
  have result := raw_meter (hh := hh) v pm pq ph (short_space pw pa) (length_poly pa)
    (space_pos a C) fixed small room (price_poly pq pa pp) (bounded pos cost) games base actor
  rw [actual_eq hh fill _ pad (Audit.original q A) U pos S v room (fun z ↦ plain_matches (e z))]
  refine ⟨timed _ _ _ _ _ U pos pm pq ph pw pa pp cost ?_, result⟩
  obtain ⟨r,pr,price⟩ := actor.2
  exact ⟨r,pr,Audit.original_price price⟩

theorem raw_relaxed (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : Short w) (pa : PolyBound a) (pos : ∀ z, 0 < a z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Costed U p)
    (ok : UniformSmall (magnitude (error hh fill (fun z ↦ plain (e z)) pad (Audit.original q A) U pos S)))
    (games : OriginalGames (h := h) S len (menus U pos) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (remaining (q := q) hh K e S
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
    Reliable m q h hh K e S (originals q A) := by
  have result := raw_meter (hh := hh) v pm pq ph (short_space pw pa) (length_poly pa)
    (space_pos a C) fixed small room (price_poly pq pa pp) (bounded pos cost) games base actor
  have near := close_of_error hh fill _ pad (Audit.original q A) U pos S v room (fun z ↦ plain_matches (e z)) ok
  exact ⟨result.1.trans near.iff_small, result.2⟩

theorem raw_rare (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : Short w) (pa : PolyBound a) (pos : ∀ z, 0 < a z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Costed U p)
    (ok : RareLow hh fill (fun z ↦ plain (e z)) pad (Audit.original q A) S C a)
    (games : OriginalGames (h := h) S len (menus U pos) X e) (base : X.base e fill pad)
    (actor : RawPolicy.Allowed X q A) :
    (UniformSmall (advantage m q h hh K e S (originals q A)) ↔
      UniformSmall (magnitude (remaining (q := q) hh K e S
        (fun _ ↦ Data.unchanged) (fun z _ ↦ originals q A z)))) ∧
    Reliable m q h hh K e S (originals q A) :=
  raw_relaxed v pm pq ph pw pa pos fixed small room pp cost (ok.rare pq U pos).small
    games base actor

end Raw

section Flex

variable {X : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}

theorem flex_finite (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : Short w) (pa : PolyBound a) (pos : ∀ z, 0 < a z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Costed U p)
    (games : DerivedGames (h := h) S len (menus U pos) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    Timed hh fill (fun z ↦ derived (enc z)) pad A U pos ∧
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (actual hh fill (fun z ↦ derived (enc z)) pad A U pos S))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  have result := flex_meter (hh := hh) parse v pm pq ph (short_space pw pa) (length_poly pa)
    (space_pos a C) fixed small room (price_poly pq pa pp) (bounded pos cost) games base actor
  rw [actual_eq hh fill _ pad A U pos S v room (fun z ↦ derived_matches (enc z) (parse z))]
  exact ⟨timed _ _ _ _ _ U pos pm pq ph pw pa pp cost actor.2, result⟩

theorem flex_relaxed (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : Short w) (pa : PolyBound a) (pos : ∀ z, 0 < a z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Costed U p)
    (ok : UniformSmall (magnitude (error hh fill (fun z ↦ derived (enc z)) pad A U pos S)))
    (games : DerivedGames (h := h) S len (menus U pos) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (remaining hh K e S
        (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A)))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode := by
  have result := flex_meter (hh := hh) parse v pm pq ph (short_space pw pa) (length_poly pa)
    (space_pos a C) fixed small room (price_poly pq pa pp) (bounded pos cost) games base actor
  have near := close_of_error hh fill _ pad A U pos S v room (fun z ↦ derived_matches (enc z) (parse z)) ok
  exact ⟨result.1.trans near.iff_small, result.2⟩

theorem flex_rare (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q)
    (ph : PolyBound h) (pw : Short w) (pa : PolyBound a) (pos : ∀ z, 0 < a z)
    (fixed : Dual.Fixed S ε) (small : Negligible ε) (room : ∀ z, Nat.clog 2 (q z + 2) < h z)
    (pp : PolyBound p) (cost : Costed U p)
    (ok : RareLow hh fill (fun z ↦ derived (enc z)) pad A S C a)
    (games : DerivedGames (h := h) S len (menus U pos) X enc) (base : X.base enc fill pad)
    (actor : FlexPolicy.Allowed X A) :
    (UniformSmall (Derived.advantage m q h hh K e S (tagged A) enc decode) ↔
      UniformSmall (magnitude (remaining hh K e S
        (fun z ↦ Derived.transform (enc z) (decode z)) (tagged A)))) ∧
      Derived.Reliable m q h hh K e S (tagged A) enc decode :=
  flex_relaxed parse v pm pq ph pw pa pos fixed small room pp cost (ok.rare pq U pos).small
    games base actor

end Flex

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
