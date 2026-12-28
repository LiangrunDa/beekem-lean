module

public import Proofs.BeeKEM.Security.PhaseLearningPruneBetween

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

variable {F : Feature m q W} {pool : Set (Trace m)} {r : Nat}
    {D : Online m q B} {i : Fin B} {x : Trace m} {α : Type}
    {v : α → Trace m} {c : α → Fin B}

open Pack.Labeling (Site Limits coords)
open Neighborhood (Coord)

def tag (W : Nat) : Site m q → Option (Fin W)
  | .inl _ => none
  | .inr (_,xs) => Feature.unpack W xs

theorem tag_eq (x y : Trace m) (a : Coord m q) :
    tag W ((Joint.limits F k y).atSite a) = tag W ((Joint.limits F k x).atSite a) ↔
      (Joint.limits F k y).atSite a = (Joint.limits F k x).atSite a := by
  cases a with
  | inl => exact iff_of_true rfl rfl
  | inr j =>
    simp only [Joint.limits,Limits.atSite,Labeling.siteOf,Feature.cut,tag,
      Feature.unpack_key,Option.some.injEq,Sum.inr.injEq,Prod.mk.injEq,true_and]
    exact ⟨congrArg (Feature.key m),fun h ↦ by
      simpa only [Feature.unpack_key,Option.some.injEq] using congrArg (Feature.unpack W) h⟩

def clash (F : Feature m q W) (k : Nat) (x y : Trace m) (a : Coord m q) : Bool :=
  let L := Joint.limits F k x
  let R := Joint.limits F k y
  R.low a && (tag W (R.atSite a) == tag W (L.atSite a)) && !L.high a

def edge (F : Feature m q W) (k : Nat) (x y : Trace m) : Bool :=
  (coords m q).any fun a ↦ clash F k x y a || clash F k y x a

theorem symm (F : Feature m q W) (k : Nat) (x y : Trace m) :
    edge F k x y = edge F k y x := by simp only [edge,Bool.or_comm]

theorem no_clash (a b : α) :
    (∀ j, clash F k (v a) (v b) j = false) ↔
      (F.data v c (Common.all m)).CompatibleWith k a b := by
  rw [Labeling.compatibleWith_iff]
  apply forall_congr'
  intro j
  rw [clash]
  simp only [Bool.and_eq_false_imp,Bool.and_eq_true,and_imp,Bool.not_eq_false',beq_iff_eq,tag_eq]
  rfl

theorem edge_iff (a b : α) :
    edge F k (v a) (v b) = false ↔
      (F.data v c (Common.all m)).CompatibleWith k a b ∧
      (F.data v c (Common.all m)).CompatibleWith k b a := by
  rw [← no_clash,← no_clash]
  simp only [edge,List.any_eq_false,Labeling.mem_coords,true_implies,
    Bool.not_eq_true,Bool.or_eq_false_iff,forall_and]

theorem wallet_iff :
    (F.data v c (Common.all m)).WalletPairs k ↔
      ∀ a b, edge F k (v a) (v b) = true → c a ≠ c b := by
  constructor
  · intro ok a b hit eq
    have no := (edge_iff (F := F) (v := v) (c := c) (k := k) a b).mpr
      ⟨ok _ _ eq.symm,ok _ _ eq⟩
    exact Bool.noConfusion (hit.symm.trans no)
  intro ok a b eq
  apply ((edge_iff (F := F) (v := v) (c := c) (k := k) a b).mp _).1
  exact Bool.eq_false_iff.mpr fun e ↦ ok _ _ e eq.symm

def rule (F : Feature m q W) : Many.Rule m q W :=
  ⟨F,fun k _ Y a b ↦ edge F k (Y a) (Y b)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
