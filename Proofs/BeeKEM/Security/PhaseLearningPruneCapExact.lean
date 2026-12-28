module

public import Proofs.BeeKEM.Security.PhaseLearningPruneCapTests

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

variable {P : Nat → Suite} {bits m q N W h w : Nat → Nat}
    (J : Cuts q N) (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    {T : Derived.Actors P bits m q} (X : Drawers P m q h w)
    (bound : ∀ z a, Game.QueryBound (T z a) (q z+1))
    {F : Fields bits m q N W} (stable : ∀ z k, F z k = F z (cap (q z+1) k))
    (r d : Nat) (pw : ∀ z, 0 < w z) (fill : ∀ z, (P z).SK) (pad : ∀ z, Bits (bits z))

include bound stable

theorem rawTests_eq {A : Wide.Actors P bits m}
    (lim : ∀ z, Game.QueryBound (A z) (q z+1)) (z k : Nat) :
    Prune.rawTests J (Exact.plans F r d) fill pad pw (Joint.records J hh K e f T X)
        hh e A d z k =
      Prune.rawTests J (Exact.plans F r d) fill pad pw (Joint.records J hh K e f T X)
        hh e A d z (cap (q z+1) k) := by
  unfold Prune.rawTests Randomize.raw
  apply congrArg Phase.collect
  funext i
  exact raw_byKey_eq J _ hh e fill pad A
    (fit_eq J hh K e f X bound stable r d pw _ i.val) lim false z k

theorem flexTests_eq (enc : ∀ z, (P z).DK → Bits (bits z))
    {A : Derived.Actors P bits m q} (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (z k : Nat) :
    Prune.flexTests J (Exact.plans F r d) fill pad pw (Joint.records J hh K e f T X)
        hh e enc A d z k =
      Prune.flexTests J (Exact.plans F r d) fill pad pw (Joint.records J hh K e f T X)
        hh e enc A d z (cap (q z+1) k) := by
  unfold Prune.flexTests Randomize.flex
  apply congrArg Phase.collect
  funext i
  refine flex_byKey_eq J _ hh e enc fill pad A ?_ lim false z k
  intro a b
  unfold ByKey.lift
  rw [fit_eq J hh K e f X bound stable r d pw _ i.val a b]

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap
