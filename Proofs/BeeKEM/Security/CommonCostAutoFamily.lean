module

public import Proofs.BeeKEM.Security.CommonCostAutoPicker
public import Proofs.BeeKEM.Security.CommonCostRouteAgreement
public import Proofs.BeeKEM.Security.CommonAutoGames

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter

open IdealSecret
open Route.Meter (Designs Implement Bounded Choose ChooseTag RawReady FlexReady)
open Census.Meter (RawAgree FlexAgree Checks)
open Select.Meter.Actor (DerivedCode originals RawPrice FlexPrice)
open Prefix.Meter (capped program program_within menuCost menuCost_poly)

abbrev Kits (P : Nat → Suite) (X I : Nat → Type) (bits m q L : Nat → Nat) :=
  ∀ z : Nat, Nat → Kit (P z) (bits z) (m z) (q z) (L z) (X z) (I z)

abbrev PlainKit (P : Nat → Suite) (X : Nat → Type) :=
  Kits P X (fun _ ↦ Unit)

abbrev TaggedKit (P : Nat → Suite) (X : Nat → Type) (bits m q : Nat → Nat) :=
  Kits P X (fun z ↦ Tags (P z) (q z)) bits m q

variable {P : Nat → Suite} {X I σ : Nat → Type} {bits m q h L u v : Nat → Nat}
    (F : Kits P X I bits m q L)

def scheme : Scheme P X I bits m q L where
  menu z k := (F z k).menu
  initial z k := (F z k).initial
  look z k := (F z k).look

def limited : Designs (fun z ↦ Report (X z) (m z) (q z)) m q L (fun _ ↦ 1) :=
  fun z k ↦ capped (F z k).menu (all (m z)) k

def menus : Implement (spread (limited F)) :=
  fun z k ↦ Adaptive.Meter.extra (Prefix.Meter.program (F z k).source (Compile.unrestricted (m z)) k)

def qualifiers (m : Nat → Nat) : Census.Meter.Checks (everyone m) :=
  fun z _ ↦ Compile.Checker.unconditional (m z)

theorem qualify (m q : Nat → Nat) :
    Census.Meter.Ready (qualifiers m) q :=
  ⟨_,PolyBound.const 1,fun _ _ _ ↦ Compile.Checker.unconditional_within⟩

def Fast (F : Kits P X I bits m q L) : Prop :=
  ∃ v, PolyBound v ∧ ∀ z k, 1 ≤ k → (F z k).Within (v z)

theorem menu_steps (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (fast : Fast F) : ∃ p, PolyBound p ∧ Bounded (menus F) p := by
  obtain ⟨v,pv,bound⟩ := fast
  refine ⟨_,(menuCost_poly pm pq pl pv (PolyBound.const 1)).add (PolyBound.const 3),?_⟩
  intro z k hk
  exact Adaptive.Meter.extra_within _ (program_within (F z k).source
    (Compile.unrestricted (m z)) k (bound z k hk).build Compile.AccessCode.unrestricted_within)

variable (B : PlainKit P X bits m q L) (C : TaggedKit P X bits m q L)
    (hh : ∀ z, 0 < h z) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (enc : ∀ z, (P z).DK → Bits (bits z)) (fill : ∀ z, (P z).SK)
    (A : Select.Meter.Actor.Original P bits m σ) (D : DerivedCode P bits m q σ)

def rawSelect : Choose (Adaptive.rawPick (scheme B).designs
    (scriptsRaw hh e fill (scheme B) (originals q A))) :=
  fun z k ↦ (B z k).rawCode (hh z) (fill z) (e z) k (A z)

def flexSelect : ChooseTag (Adaptive.flexPick (scheme C).designs
    (scripts (scheme C) hh (Select.Meter.Actor.tagged D) fill (fun z ↦ derived (enc z)))) :=
  fun z k ↦ (C z k).flexCode (hh z) (fill z) (enc z) k (D z)

theorem raw_agree : RawAgree (spread (limited B)) (spread (scheme B).designs)
    (Adaptive.rawPick (scheme B).designs (scriptsRaw hh e fill (scheme B) (originals q A))) :=
  fun z k ↦ (B z k).raw_eq (hh z) (fill z) (e z) k (A z)

theorem flex_agree : FlexAgree (spread (limited C)) (spread (scheme C).designs)
    (Adaptive.flexPick (scheme C).designs
      (scripts (scheme C) hh (Select.Meter.Actor.tagged D) fill (fun z ↦ derived (enc z)))) :=
  fun z k ↦ (C z k).flex_eq (hh z) (fill z) (enc z) k (D z)

variable (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h) (pl : PolyBound L)

include pm pq ph pl

theorem raw_ready (fast : Fast B) (pu : PolyBound u) (price : RawPrice q u A) :
    RawReady (menus B) (rawSelect B hh e fill A) := by
  refine ⟨pl.clog_two,menu_steps B pm pq pl fast,?_⟩
  obtain ⟨v,pv,bound⟩ := fast
  exact ⟨_,Kit.cost_poly pm pq ph pl pu pv,fun z k hk r ↦
    (B z k).raw_within (hh z) (fill z) (e z) k (A z) r (bound z k hk) (price z)⟩

theorem flex_ready (fast : Fast C) (pu : PolyBound u) (price : FlexPrice u D) :
    FlexReady (menus C) (flexSelect C hh enc fill D) := by
  refine ⟨pl.clog_two,menu_steps C pm pq pl fast,?_⟩
  obtain ⟨v,pv,bound⟩ := fast
  exact ⟨_,Kit.tagged_poly pm pq ph pl pu pv,fun z k hk r ↦
    (C z k).flex_within (hh z) (fill z) (enc z) k (D z) r (bound z k hk) (price z)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Meter
