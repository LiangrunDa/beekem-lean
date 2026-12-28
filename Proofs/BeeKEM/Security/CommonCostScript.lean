module

public import Proofs.BeeKEM.Security.CommonCostCatalog
public import Proofs.BeeKEM.Security.LotteryCostScriptEndpoint
public import Proofs.BeeKEM.Security.CommonConcrete

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Fixed

open MeasureTheory IdealSecret Batch.Path
open Lottery.Script (Flags Respects preferred Tables Groups)
open Meter.Actor (originals tagged)
open scoped ENNReal

section Single

variable {m q k n h : Nat} (f : Flags m)

def menu (q : Nat) : Menu m q 1 where
  mask _ := preferred f (Fin.last q)
  fallback := 0

theorem row (i : Slot q) : ((menu f q).mask 0).row i = true := by
  rcases (Fin.le_last i).eq_or_lt with rfl | lt
  · simp [menu,preferred,Cover.mask]
  · simp [menu,preferred,Cover.mask,lt.ne,lt]

def source (q : Nat) : Source (menu f q) :=
  Source.byBits (fun _ a ↦ ⟨f.get a,2⟩) (fun _ _ ↦ ⟨true,2⟩)
    (fun _ _ ↦ rfl) (fun _ i ↦ (row f i).symm)

theorem within_source (q : Nat) : (source f q).Within (Source.cache m q 2) :=
  Source.byBits_within _ _ _ _ (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)

theorem chosen {t : Transcript (User m)} (ok : Respects f t) :
    (menu f q).chosen k (all m) t = true :=
  ((menu f q).chosen_iff k (all m) t).mpr
    ⟨0,fun i _ ↦ row f i,ok.rostered (Fin.last q),ok.wallet k (Fin.last q)⟩

theorem reads {P : Suite} (A : Player P n m) :
    Public.Reads (fun a c ↦ all m a c = true) A := by
  simpa only [all,eq_self] using Public.Reads.all A

variable {P : Suite} [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    {T : Lottery.Script.TableCode m n q} (hh : 0 < h) (K : Keys P)
    (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (g : Transform (Draw P m q h) n) (pick : (Slot q → P.PK) → Lottery.Script.Tags P q)

theorem missed (ok : Lottery.Script.valid T f = true) (b : Bool) :
    Residual.missed ((menu f q).chosen k (all m)) hh K e g S
      (fun ids ↦ (Lottery.Script.code T (pick ids)).player (q+1)) k b = 0 := by
  apply Residual.missed_eq_zero
  refine ae_of_all _ fun x y _ ↦ ?_
  apply chosen
  exact Lottery.Script.respects T (pick (Derived.tags x)) f
    (((generate m q h hh K e).derived g).game) k (fun _ ↦ b) (x,y) ok

theorem gap (ok : Lottery.Script.valid T f = true) :
    Residual.gap ((menu f q).chosen k (all m)) hh K e g S
      (fun ids ↦ (Lottery.Script.code T (pick ids)).player (q+1)) k = 0 := by
  exact sub_eq_zero.mpr ((missed (k := k) f hh K e S g pick ok true).trans
    (missed (k := k) f hh K e S g pick ok false).symm)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

open AllowedTargets

variable {f hh K e S} (fill : P.SK) (pad : Bits n) (v : Two.Consistent S K)
    (room : Nat.clog 2 (q+2) < h) (independent : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    {ε : ℝ≥0∞} (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)

include v room independent fixed

theorem raw_guarantee (ok : Lottery.Script.valid T f = true) :
    let J := (menu f q).design k (all m)
    let A := (Lottery.Script.code T (P := P) none).player (q+1)
    let D := combine (rawSet J hh e fill A pad)
    OriginalResult q hh K e S A k
      (2 * ((q+1 : Nat) : ℝ) * h * Raw.oneBound D (Plain.supply S n m q h)) ε := by
  simpa only [Nat.cast_one,mul_one] using
    raw_of_zero (B := 1) (hh := hh) (e := e) (A := (Lottery.Script.code T (P := P) none).player (q+1))
      fill pad v room independent fixed (by decide) rfl ((menu f q).sound k (all m))
      (Meter.Actor.queryBound _ _) (reads _) (missed (k := k) f hh K e S Data.unchanged (fun _ ↦ none) ok false)

theorem flex_guarantee {decode : Bits n → P.SK} {enc : P.DK → Bits n}
    (parse : Function.LeftInverse decode e)
    (uniformKey : MeasurePreserving enc S.keys (uniform n))
    (ok : Lottery.Script.valid T f = true) :
    let J := (menu f q).design k (all m)
    let A := Meter.Actor.select (Lottery.Script.tagged P T)
    let D := combine (flexSet J hh enc fill A pad)
    DerivedResult hh K e enc decode S A k
      (2 * ((q+1 : Nat) : ℝ) * h * Flex.oneBound D (Plain.supply S n m q h)) ε := by
  simpa only [Nat.cast_one,mul_one] using
    flex_of_zero (B := 1) (hh := hh) (A := Meter.Actor.select (Lottery.Script.tagged P T))
      fill pad v room independent fixed (by decide) rfl ((menu f q).sound k (all m)) parse
      (Meter.Actor.select_queries _) uniformKey (fun _ ↦ reads _)
      (missed (k := k) f hh K e S (Derived.transform enc decode) some ok false)

end Single

variable {P : Nat → Suite} {bits m q h : Nat → Nat} (f : Groups m)

def choices (q : Nat → Nat) : Catalog m q (fun _ ↦ 1) := fun z _ ↦ menu (f z) (q z)
def builders (q : Nat → Nat) : Builders (choices f q) := fun z _ ↦ source (f z) (q z)

def engine (q : Nat → Nat) := search (builders f q) (unrestrictedReaders m)

theorem build (q : Nat → Nat) :
    BuildTime (builders f q) (fun z ↦ Source.cache (m z) (q z) 2) :=
  fun _ _ _ ↦ within_source _ _

theorem cost (pm : PolyBound m) (pq : PolyBound q) :
    ∃ p, PolyBound p ∧ Engine.Bounded (engine f q) p :=
  ⟨_,price_poly pm pq (PolyBound.const 1) (Source.cache_poly pm pq (PolyBound.const 2))
    (PolyBound.const 1), bounded (builders f q) (unrestrictedReaders m) (build f q) (read_all m)⟩

open Lottery.Script (rawPolicy flexPolicy rawAllowed flexAllowed)
open Residual (magnitude)

theorem zero {a : Residual.Amount} (eq : ∀ z k, a z k = 0) :
    UniformSmall (magnitude a) :=
  ⟨_, Negligible.zero, fun z k _ ↦ by simp [magnitude,eq]⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {ε : Nat → ℝ≥0∞} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {len : ∀ z, (P z).SK → Nat}

section Endpoints

variable {f} {T : Tables m bits q}
    (v : Dual.Consistent K S) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z + 2) < h z)

include v pm pq ph fixed small room

theorem raw (games : OriginalGames (h := h) S len (engine f q) (rawPolicy P m q e fill pad) e)
    (ok : Lottery.Script.Valid T f) :
    UniformSmall (advantage m q h hh K e S (originals q (Lottery.Script.rawCode P T))) ∧
      Reliable m q h hh K e S (originals q (Lottery.Script.rawCode P T)) := by
  have result := raw_menu (hh := hh) (A := Lottery.Script.rawCode P T)
    (X := rawPolicy P m q e fill pad) (fill := fill) (pad := pad)
    v pm pq ph (PolyBound.const 1) fixed small room
    (Source.cache_poly pm pq (PolyBound.const 2)) (PolyBound.const 1) (build f q) (read_all m)
    (fun _ _ _ ↦ reads _) games ⟨rfl,rfl,rfl⟩ (rawAllowed P e fill pad T pq)
  refine ⟨result.1.mpr (zero fun z k ↦ ?_),result.2⟩
  exact gap (k := k) (f z) (hh z) (K z) (e z) (S z) Data.unchanged (fun _ ↦ none) (ok z)

theorem flex {enc : ∀ z, (P z).DK → Bits (bits z)} {decode : ∀ z, Bits (bits z) → (P z).SK}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (games : DerivedGames (h := h) S len (engine f q) (flexPolicy P m q enc fill pad) enc)
    (ok : Lottery.Script.Valid T f) :
    UniformSmall (Derived.advantage m q h hh K e S
      (tagged (Lottery.Script.flexCode P T)) enc decode) ∧
    Derived.Reliable m q h hh K e S (tagged (Lottery.Script.flexCode P T)) enc decode := by
  have result := flex_menu (hh := hh) (A := Lottery.Script.flexCode P T)
    (X := flexPolicy P m q enc fill pad) (enc := enc) (fill := fill) (pad := pad)
    v pm pq ph (PolyBound.const 1) fixed small room
    (Source.cache_poly pm pq (PolyBound.const 2)) (PolyBound.const 1) (build f q) (read_all m)
    parse (fun _ _ _ _ ↦ reads _) games ⟨rfl,rfl,rfl⟩ (flexAllowed P enc fill pad T pq)
  refine ⟨result.1.mpr (zero fun z k ↦ ?_),result.2⟩
  exact gap (k := k) (f z) (hh z) (K z) (e z) (S z) (Derived.transform (enc z) (decode z))
    some (ok z)

end Endpoints

section Protocol

open Varying (height poly_height)

variable {M : Nat} {flags : Groups (fun _ ↦ M)}
    (v : Dual.Consistent K S) (pq : PolyBound q)
    (fixed : Dual.Fixed S ε) (small : Negligible ε)

include v pq fixed small

theorem raw_secure (games : OriginalGames (h := height q) S len (engine flags q)
    (rawPolicy P (fun _ ↦ M) q e fill pad) e) :
    let D := protocol q (height q) (Varying.positive q) K e S M
    D.experiment.Secure (Lottery.Script.RawClass flags q) ∧ ∀ B, Lottery.Script.RawClass flags q B →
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
    let eligible := fun B ↦ Lottery.Script.FlexClass flags (Derived.actors B)
    D.Secure eligible ∧ ∀ B, eligible B →
      (Derived.executions M q (height q) (Varying.positive q) K e enc decode B).Correct D.law ∧
      UniformSmall (D.excess B) := by
  apply Derived.secure_full
  rintro B ⟨u,ok,eq⟩
  rw [← eq]
  exact flex (hh := Varying.positive q) v (PolyBound.const M) pq (poly_height pq)
    fixed small (fun _ ↦ Nat.lt_succ_self _) parse games ok

end Protocol

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Fixed
