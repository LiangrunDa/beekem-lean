module

public import Proofs.BeeKEM.Security.LotteryCostScriptFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Script

open MeasureTheory IdealSecret Batch.Path
open scoped ENNReal
open Retry.Compile (OriginalGames DerivedGames)
open Meter.Actor (originals)

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

section Static

variable {T : Tables m bits q} {f : Groups m} (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (g : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))

theorem Valid.audit (ok : Valid T f)
    (pick : ∀ z, (Slot (q z) → (P z).PK) → Tags (P z) (q z)) :
    let A : Derived.Actors P bits m q :=
      fun z t ↦ (code (T z) (pick z t)).player (q z + 1)
    Retry.Frequent (options f q) hh K e S g A two ∧ Audit.Clear hh K e S g A := by
  have trace (z k : Nat) (b : Bool) (x : Draw (P z) (m z) (q z) (h z))
      (y : Nat → Bits (bits z)) :
      let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
      let A := (code (T z) (pick z (Derived.tags x))).player (q z + 1)
      Respects (f z) (Public.visible ((D.derived (g z)).game.run A k (fun _ ↦ b) (x,y))) :=
    respects (T z) (pick z (Derived.tags x)) (f z)
      (((generate (m z) (q z) (h z) (hh z) (K z) (e z)).derived (g z)).game)
      k (fun _ ↦ b) (x,y) (ok z)
  refine ⟨fun z k _ b ↦ Filter.Eventually.of_forall fun x y _ _ ↦ ?_,
    fun z k _ b ↦ Filter.Eventually.of_forall fun x y _ ↦ ?_⟩
  · exact (trace z k b x y).rich k (q z)
  · exact (trace z k b x y).passes k (q z)

end Static

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
variable {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {ε : Nat → ℝ≥0∞}
    {len : ∀ z, (P z).SK → Nat} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {f : Groups m} {T : Tables m bits q}

section Members

variable (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include v pm pq ph fixed small room

section Raw

variable (games : OriginalGames (h := h) S len (engine f q) (rawPolicy P m q e fill pad) e)
include games

theorem raw_finite (T : Tables m bits q) :
    (UniformSmall (advantage m q h hh K e S (originals q (rawCode P T))) ↔
      UniformSmall (Residual.magnitude (Retry.Compile.actual hh fill (fun z ↦ plain (e z)) pad
        (Audit.original q (rawCode P T)) (catalog f q) two_pos S))) ∧
    Reliable m q h hh K e S (originals q (rawCode P T)) :=
  (Retry.Compile.raw_finite (hh := hh) (A := rawCode P T)
    (X := rawPolicy P m q e fill pad) (fill := fill) (pad := pad) v pm pq ph (short pm pq) two_poly two_pos fixed small room
    (item_poly pm pq) (costed f q) games ⟨rfl,rfl,rfl⟩ (rawAllowed P e fill pad T pq)).2

theorem raw (ok : Valid T f) :
    UniformSmall (advantage m q h hh K e S (originals q (rawCode P T))) ∧
      Reliable m q h hh K e S (originals q (rawCode P T)) := by
  have audit := ok.audit hh K e S (fun _ ↦ Data.unchanged) (fun _ _ ↦ none)
  have res := Retry.Compile.raw (hh := hh) (A := rawCode P T)
    (X := rawPolicy P m q e fill pad) (fill := fill) (pad := pad) v pm pq ph (short pm pq) two_poly two_pos fixed small
    room (item_poly pm pq) (costed f q) audit.1 games ⟨rfl,rfl,rfl⟩ (rawAllowed P e fill pad T pq)
  exact ⟨res.1.mpr audit.2.small,res.2⟩

end Raw

section Flex

variable {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedGames (h := h) S len (engine f q) (flexPolicy P m q enc fill pad) enc)

include parse games

theorem flex_finite (T : Tables m bits q) :
    (UniformSmall (Derived.advantage m q h hh K e S (Meter.Actor.tagged (flexCode P T)) enc decode) ↔
      UniformSmall (Residual.magnitude (Retry.Compile.actual hh fill (fun z ↦ derived (enc z)) pad
        (flexCode P T) (catalog f q) two_pos S))) ∧
    Derived.Reliable m q h hh K e S (Meter.Actor.tagged (flexCode P T)) enc decode :=
  (Retry.Compile.flex_finite (hh := hh) (A := flexCode P T)
    (X := flexPolicy P m q enc fill pad) (enc := enc) (fill := fill) (pad := pad) parse v pm pq ph (short pm pq) two_poly two_pos fixed small
    room (item_poly pm pq) (costed f q) games ⟨rfl,rfl,rfl⟩ (flexAllowed P enc fill pad T pq)).2

theorem flex (ok : Valid T f) :
    UniformSmall (Derived.advantage m q h hh K e S (Meter.Actor.tagged (flexCode P T)) enc decode) ∧
      Derived.Reliable m q h hh K e S (Meter.Actor.tagged (flexCode P T)) enc decode := by
  have audit := ok.audit hh K e S (fun z ↦ Derived.transform (enc z) (decode z)) (fun _ ↦ some)
  have res := Retry.Compile.flex (hh := hh) (A := flexCode P T)
    (X := flexPolicy P m q enc fill pad) (enc := enc) (fill := fill) (pad := pad) parse v pm pq ph (short pm pq) two_poly two_pos fixed
    small room (item_poly pm pq) (costed f q) audit.1 games ⟨rfl,rfl,rfl⟩
    (flexAllowed P enc fill pad T pq)
  exact ⟨res.1.mpr audit.2.small,res.2⟩

end Flex
end Members

section Protocol

open Varying (height poly_height)

def RawClass (f : Groups m) (q : Nat → Nat) (A : Actors P bits m) : Prop :=
  ∃ u : Tables m bits q, Valid u f ∧ originals q (rawCode P u) = A

def FlexClass (f : Groups m) (A : Derived.Actors P bits m q) : Prop :=
  ∃ u : Tables m bits q, Valid u f ∧ Meter.Actor.tagged (flexCode P u) = A

variable {M : Nat} {flags : Groups (fun _ ↦ M)}
    (v : Dual.Consistent K S) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pq fixed small

theorem raw_secure (games : OriginalGames (h := height q) S len (engine flags q)
    (rawPolicy P (fun _ ↦ M) q e fill pad) e) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (RawClass flags q) ∧ ∀ B, RawClass flags q B →
      (D.runs B).Correct D.experiment.law ∧ UniformSmall (D.experiment.excess B) := by
  apply Plain.secure_full
  rintro _ ⟨u,ok,rfl⟩
  exact raw (hh := Varying.positive q) v (PolyBound.const M) pq (poly_height pq)
    fixed small (fun _ ↦ Nat.lt_succ_self _) games ok

theorem flex_secure {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedGames (h := height q) S len (engine flags q)
      (flexPolicy P (fun _ ↦ M) q enc fill pad) enc) :
    let D := Derived.family M q (height q) (Varying.positive q) K e S enc decode
    let eligible := fun B ↦ FlexClass flags (Derived.actors B)
    D.Secure eligible ∧ ∀ B, eligible B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) := by
  apply Derived.secure_full
  rintro B ⟨u,ok,eq⟩
  rw [← eq]
  exact flex (hh := Varying.positive q) v (PolyBound.const M) pq (poly_height pq)
    fixed small (fun _ ↦ Nat.lt_succ_self _) parse games ok

end Protocol

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Script
