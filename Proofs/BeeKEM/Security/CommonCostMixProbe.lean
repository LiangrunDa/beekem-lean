module

public import Proofs.BeeKEM.Security.CommonCostMix
public import Proofs.BeeKEM.Security.CommonCostCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected

open IdealSecret
open AllowedTargets (combine)
open Meter.Actor (Code Tagged select RawPrice FlexPrice originals tagged DerivedCode)
open Lottery (Short)

section Menu

variable {P : Suite} {σ : Type} {m q n h w L p b v u : Nat}
    (C : Menu m q w) (Lpos : 0 < L) (k : Nat) (use : Access m) (r : Residual.Rule m)
    (hh : 0 < h) (e : P.SK ↪ Bits n) (enc : P.DK → Bits n)
    (fill : P.SK) (pad : Bits n)

def rawAux (A : Player P n m) :=
  combine fun s : Fin (w^L) ↦
    combine (Mass.rawSet ((C.draw Lpos s).design k use) r hh e fill A pad)

def flexAux (A : Derived.Tagged P n m q) :=
  combine fun s : Fin (w^L) ↦
    combine (Mass.flexSet ((C.draw Lpos s).design k use) r hh enc fill A pad)

variable {C use r} (V : Source C) (U : AccessCode use) (R : Checker r)
    (A : Code P m n σ) (B : Tagged P m n q σ)

def rawExtra : Raw.Machine.Code (rawAux C Lpos k use r hh e fill pad (A.player (q+1))) :=
  mergeRaw (fun s ↦ ((V.draw Lpos s).program U k).rawProbe R hh fill pad e A) (samplePrice w L)

def flexExtra : Flex.Machine.Code (flexAux C Lpos k use r hh enc fill pad (select B)) :=
  mergeFlex (fun s ↦ ((V.draw Lpos s).program U k).flexProbe R hh fill B pad enc) (samplePrice w L)

def extra (m q h w L b p v u : Nat) :=
  Program.probeBound q h (Wide.count m q h) (Source.price m q L (b+8) p) v u + 8 + samplePrice w L

theorem rawExtra_steps (build : V.Within b) (access : U.Within p) (check : R.Within q v)
    (price : A.Within (q+1) u) :
    Raw.Machine.Limited (rawExtra Lpos k hh e fill pad V U R A) (extra m q h w L b p v u) :=
  mergeRaw_steps (V := fun s ↦ ((V.draw Lpos s).program U k).rawProbe R hh fill pad e A)
    (fun s ↦ ((V.draw Lpos s).program U k).rawProbe_steps R hh fill pad e A
      ((V.draw Lpos s).within U k (V.draw_within _ _ build) access) check price) _

theorem flexExtra_steps (build : V.Within b) (access : U.Within p) (check : R.Within q v)
    (price : Meter.Actor.Fits B u) :
    Flex.Machine.Limited (flexExtra Lpos k hh enc fill pad V U R B) (extra m q h w L b p v u) :=
  mergeFlex_steps (V := fun s ↦ ((V.draw Lpos s).program U k).flexProbe R hh fill B pad enc)
    (fun s ↦ ((V.draw Lpos s).program U k).flexProbe_steps R hh fill B pad enc
      ((V.draw Lpos s).within U k (V.draw_within _ _ build) access) check price) _

end Menu

variable {P : Nat → Suite} {bits m q h w L b p v u : Nat → Nat} {σ : Nat → Type}
    {C : Catalog m q w} {use : Schedule m} {r : Residual.Rules m}

theorem extra_poly (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pw : Short w)
    (pl : PolyBound L) (pb : PolyBound b) (pp : PolyBound p) (pv : PolyBound v) (pu : PolyBound u) :
    PolyBound (fun z ↦ extra (m z) (q z) (h z) (w z) (L z) (b z) (p z) (v z) (u z)) :=
  let lookup := Source.price_poly pm pq pl (pb.add (PolyBound.const 8)) pp
  ((Coverage.cost_poly pm pq ph lookup pv pu).add (PolyBound.const 8)).add (sample_poly pw pl)

variable (C : Catalog m q w) (use : Schedule m) (r : Residual.Rules m)
    (pos : ∀ z, 0 < L z) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))

abbrev RawTasks (P : Nat → Suite) (bits m q h w L : Nat → Nat) :=
  Direct.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (count w L q)

abbrev FlexTasks (P : Nat → Suite) (bits m q h w L : Nat → Nat) :=
  Flex.Plans P (Plain.Tapes P bits m q h) bits h (sizes m q h) (count w L q)

def rawPlans (A : Actors P bits m) : RawTasks P bits m q h w L :=
  fun z k ↦ rawCells (C z k) (pos z) k (use z k) (hh z) (e z) (fill z) (pad z) (A z)

def rawProbes (A : Actors P bits m) : RawTasks P bits m q h w L :=
  fun z k ↦ rawAux (C z k) (pos z) k (use z k) (r z k) (hh z) (e z) (fill z) (pad z) (A z)

def flexPlans (A : Derived.Actors P bits m q) : FlexTasks P bits m q h w L :=
  fun z k ↦ flexCells (C z k) (pos z) k (use z k) (hh z) (enc z) (fill z) (pad z) (A z)

def flexProbes (A : Derived.Actors P bits m q) : FlexTasks P bits m q h w L :=
  fun z k ↦ flexAux (C z k) (pos z) k (use z k) (r z k) (hh z) (enc z) (fill z) (pad z) (A z)

variable {C use r} (V : Builders C) (U : Readers use) (R : Checks r)
    (A : Meter.Actor.Original P bits m σ) (B : DerivedCode P bits m q σ)

def rawDevices : Original.Devices (rawPlans C use pos hh e fill pad (originals q A)) :=
  fun z k ↦ raw (pos z) k (hh z) (e z) (fill z) (pad z) (V z k) (U z k) (A z)

def rawAuxDevices : Original.Devices (rawProbes C use r pos hh e fill pad (originals q A)) :=
  fun z k ↦ rawExtra (pos z) k (hh z) (e z) (fill z) (pad z) (V z k) (U z k) (R z k) (A z)

def flexDevices : Flex.Machine.Devices (flexPlans C use pos hh enc fill pad (tagged B)) :=
  fun z k ↦ flex (pos z) k (hh z) (enc z) (fill z) (pad z) (V z k) (U z k) (B z)

def flexAuxDevices : Flex.Machine.Devices (flexProbes C use r pos hh enc fill pad (tagged B)) :=
  fun z k ↦ flexExtra (pos z) k (hh z) (enc z) (fill z) (pad z) (V z k) (U z k) (R z k) (B z)

variable (build : BuildTime V b) (access : ReadTime U p)
include build access

theorem raw_bounded (price : RawPrice q u A) :
    Original.Bounded (rawDevices pos hh e fill pad V U A)
      (fun z ↦ charge (m z) (q z) (h z) (w z) (L z) (b z) (p z) (u z)) :=
  fun z k hk ↦ rawLimited _ _ _ _ _ _ _ _ _ (build z k hk) (access z k hk) (price z)

theorem rawAux_bounded (check : CheckTime R q v) (price : RawPrice q u A) :
    Original.Bounded (rawAuxDevices pos hh e fill pad V U R A)
      (fun z ↦ extra (m z) (q z) (h z) (w z) (L z) (b z) (p z) (v z) (u z)) :=
  fun z k hk ↦ rawExtra_steps _ _ _ _ _ _ _ _ _ _ (build z k hk) (access z k hk)
    (check z k hk) (price z)

theorem flex_bounded (price : FlexPrice u B) :
    Flex.Machine.Bounded (flexDevices pos hh enc fill pad V U B)
      (fun z ↦ charge (m z) (q z) (h z) (w z) (L z) (b z) (p z) (u z)) :=
  fun z k hk ↦ flexLimited _ _ _ _ _ _ _ _ _ (build z k hk) (access z k hk) (price z)

theorem flexAux_bounded (check : CheckTime R q v) (price : FlexPrice u B) :
    Flex.Machine.Bounded (flexAuxDevices pos hh enc fill pad V U R B)
      (fun z ↦ extra (m z) (q z) (h z) (w z) (L z) (b z) (p z) (v z) (u z)) :=
  fun z k hk ↦ flexExtra_steps _ _ _ _ _ _ _ _ _ _ (build z k hk) (access z k hk)
    (check z k hk) (price z)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile.Selected
