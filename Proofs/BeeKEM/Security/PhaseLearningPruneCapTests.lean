module

public import Proofs.BeeKEM.Security.PhaseLearningPruneCapProgram
public import Proofs.BeeKEM.Security.PhaseByKeyAudit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap

open IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Keyed (Policy)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

section Stage

variable {P : Suite} {m q h bits N B : Nat} (J : Partition (q+1) N)
    (hh : 0 < h) (fill : P.SK) (pad : Bits bits) (e : P.SK ↪ Bits bits)

theorem raw_stage_eq (D : Policy P m q h B) {A : Wide.Player P bits m}
    (lim : Game.QueryBound A (q+1)) (d : Seed bits N (q+1)) (k : Nat) :
    D.original hh fill k pad e (Phase.stage J k d A) =
      D.original hh fill (cap (q+1) k) pad e (Phase.stage J (cap (q+1) k) d A) := by
  funext p
  rw [original_eq D hh fill k pad e (stage_limit k J d lim) p,stage_eq J k d lim]

theorem flex_stage_eq (F : Policy.Family P m q h B) (enc : P.DK → Bits bits)
    {A : Derived.Tagged P bits m q} (lim : ∀ a, Game.QueryBound (A a) (q+1))
    (d : Seed bits N (q+1)) (k : Nat) :
    Policy.exported F hh fill k pad e enc (fun a ↦ Phase.stage J k d (A a)) =
      Policy.exported F hh fill (cap (q+1) k) pad e enc
        (fun a ↦ Phase.stage J (cap (q+1) k) d (A a)) := by
  funext p
  have same : (fun a ↦ Phase.stage J k d (A a)) =
      (fun a ↦ Phase.stage J (cap (q+1) k) d (A a)) :=
    funext fun a ↦ stage_eq J k d (lim a)
  rw [exported_eq F hh fill k pad e enc (fun a ↦ stage_limit k J d (lim a)) p,same]

end Stage

variable {P : Nat → Suite} {bits m q h N B : Nat → Nat}
    (J : Cuts q N) (C : ByKey.Audit bits q N)

section Raw

variable (U : ByKey.Original P bits m q h N B) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (fill : ∀ z, (P z).SK)
    (pad : ∀ z, Bits (bits z)) (A : Wide.Actors P bits m)
    (stableC : ∀ z k, C z k = C z (cap (q z+1) k))
    (stableU : ∀ z k, U z k = U z (cap (q z+1) k))
    (lim : ∀ z, Game.QueryBound (A z) (q z+1))

include stableU lim

theorem raw_byKey_eq (p : Bool) (z k : Nat) :
    ByKey.rawTests J U hh e fill pad A p z k =
      ByKey.rawTests J U hh e fill pad A p z (cap (q z+1) k) := by
  unfold ByKey.rawTests
  apply congrArg Phase.collect
  funext d
  rw [stableU z k,raw_stage_eq (J z) (hh z) (fill z) (pad z) (e z) _ (lim z) d k]

include stableC in
theorem raw_audit_eq (p : Bool) (z k : Nat) :
    ByKey.Audit.rawTests J C U hh e fill pad A p z k =
      ByKey.Audit.rawTests J C U hh e fill pad A p z (cap (q z+1) k) := by
  unfold ByKey.Audit.rawTests
  apply congrArg Phase.collect
  funext d
  rw [stableC z k,stableU z k,raw_stage_eq (J z) (hh z) (fill z) (pad z) (e z) _ (lim z) d k]

end Raw

section Flex

variable (U : ByKey.Tagged P bits m q h N B) (hh : ∀ z, 0 < h z)
    (e : ∀ z, (P z).SK ↪ Bits (bits z)) (enc : ∀ z, (P z).DK → Bits (bits z))
    (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z)) (A : Derived.Actors P bits m q)
    (stableC : ∀ z k, C z k = C z (cap (q z+1) k))
    (stableU : ∀ z k, U z k = U z (cap (q z+1) k))
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))

include stableU lim

theorem flex_byKey_eq (p : Bool) (z k : Nat) :
    ByKey.flexTests J U hh e enc fill pad A p z k =
      ByKey.flexTests J U hh e enc fill pad A p z (cap (q z+1) k) := by
  unfold ByKey.flexTests
  apply congrArg Phase.collect
  funext d
  rw [stableU z k,flex_stage_eq (J z) (hh z) (fill z) (pad z) (e z) _ (enc z) (lim z) d k]

include stableC in
theorem flex_audit_eq (p : Bool) (z k : Nat) :
    ByKey.Audit.flexTests J C U hh e enc fill pad A p z k =
      ByKey.Audit.flexTests J C U hh e enc fill pad A p z (cap (q z+1) k) := by
  unfold ByKey.Audit.flexTests
  apply congrArg Phase.collect
  funext d
  rw [stableC z k,stableU z k,flex_stage_eq (J z) (hh z) (fill z) (pad z) (e z) _ (enc z) (lim z) d k]

end Flex

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap
