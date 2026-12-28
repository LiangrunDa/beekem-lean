module

public import Proofs.BeeKEM.Security.PhaseLearningColorPolarMain
public import Proofs.BeeKEM.Security.PhaseLocalCyclesFamily
public import Proofs.BeeKEM.Security.PhaseWindowCausal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide Wide.Select Wide.Select.Common
open Neighborhood (Coord value)
open Pack (Feature Labeling Online)
open Pack.Labeling (Palette Site Limits Buckets)
open HeldOut (Trace)
open Joint (limits)

open Pack (throughRow Serial)
open Phase.LocalCycles (policy)
open Phase.Renew (chosen read)
open IdealSecret SingleChallenge

variable {m q k n c e lo hi : Nat} {i : Wide.Slot q}
    {x y t : Trace m} {u : User m} {qs ys : List (Query (User m))}

def field (m q : Nat) : Feature m q 2 :=
  ⟨fun i xs ↦ finTwoEquiv.symm (read (policy m 0) i xs)⟩

def program (m q : Nat) : Feature.Program (field m q) where
  run i xs :=
    let b := (LocalCycles.Meter.table m q 0).scan i xs
    ⟨finTwoEquiv.symm b.value,b.steps+2⟩
  value i xs := by
    simp only [Renew.Table.scan_value,LocalCycles.Meter.table_policy (Nat.zero_le _),field]

theorem within (m q : Nat) : (program m q).Within (Renew.Table.price q+2) :=
  fun i _ len _ ↦ Nat.add_le_add_right ((LocalCycles.Meter.table m q 0).scan_steps i len) 2

def fields (bits m q N : Nat → Nat) : Fields bits m q N (fun _ ↦ 2) :=
  fun z _ _ ↦ field (m z) (q z)

def programs (bits m q N : Nat → Nat) : Programs (fields bits m q N) :=
  fun z _ _ ↦ ⟨program (m z) (q z),3*(m z+1)+8⟩

theorem ready {bits m q N : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    Greedy.Meter.Ready (programs bits m q N) := by
  have load := ((PolyBound.const 3).mul (pm.add (PolyBound.const 1))).add (PolyBound.const 8)
  refine ⟨_,load.add ((Renew.Table.price_poly pq).add (PolyBound.const 2)),?_⟩
  exact fun _ _ _ _ ↦ ⟨Nat.le_add_right _ _,fun i xs len v ↦
    (within _ _ i xs len v).trans (Nat.le_add_left _ _)⟩

theorem through (change : List.Forall₂ Weakens qs ys) :
    List.Forall₂ Weakens (throughRow i qs) (throughRow i ys) := by
  induction change with
  | nil => exact .nil
  | cons h _ ih =>
    cases h with
    | same r =>
      rw [throughRow,throughRow]
      split <;> exact .cons (.same _) (by first | exact .nil | exact ih)
    | hide a j op => exact .cons (.hide a j op) ih

theorem tail (change : List.Forall₂ Weakens qs ys) :
    List.Forall₂ Weakens qs.dropLast ys.dropLast := by
  induction change with
  | nil => exact .nil
  | cons h r ih =>
    cases r with
    | nil => exact .nil
    | cons => exact .cons h ih

def author : Option (Query (User m)) → Option (User m)
  | some (.update a _) => some a
  | _ => none

theorem last (change : List.Forall₂ Weakens qs ys) : author qs.getLast? = author ys.getLast? := by
  induction change with
  | nil => rfl
  | cons h r ih =>
    cases r with
    | nil => cases h <;> rfl
    | cons => exact ih

theorem unchanged (change : List.Forall₂ Weakens qs ys) (j : Nat) :
    Renew.left u 1 j qs = Renew.left u 1 j ys := by
  induction change generalizing j with
  | nil => rfl
  | cons h _ ih =>
    cases h with
    | same r => exact ih _
    | hide => exact ih j

theorem plain :
    read (policy m 0) i qs = match author qs.getLast? with
      | some a => decide (0 < Renew.left a 1 0 qs.dropLast)
      | none => false := by
  simp only [Renew.read,policy]
  cases qs.getLast? with
  | none => rfl
  | some z => cases z <;> rfl

theorem chosen_zero (change : List.Forall₂ Weakens qs ys) :
    chosen (policy m 0) qs i = chosen (policy m 0) ys i := by
  have h := through (i := i) change
  rw [chosen,chosen,plain,plain,last h]
  cases author (throughRow i ys).getLast? with
  | none => rfl
  | some a => simp only [unchanged (u := a) (tail h)]

theorem chosen_iff :
    chosen (policy m c) qs i = true ↔ i.val+1 ≤ c ∨ chosen (policy m 0) qs i = true := by
  simp only [Renew.chosen,Renew.read,policy]
  by_cases h : i.val+1 ≤ c
  · erw [ite_eq_left h]
    exact iff_of_true rfl (Or.inl h)
  erw [ite_eq_right h,ite_eq_right (show ¬i.val+1 ≤ 0 by omega)]
  simp only [h,false_or]

theorem chosen_eq (change : List.Forall₂ Weakens qs ys) :
    chosen (policy m c) qs i = chosen (policy m c) ys i := by
  exact Bool.eq_iff_iff.mpr <| chosen_iff.trans <|
    (or_congr Iff.rfl (Bool.eq_iff_iff.mp (chosen_zero change))).trans chosen_iff.symm

theorem same (h : tag 2 ((limits (field m q) k x).atSite (.inr i)) =
    tag 2 ((limits (field m q) k y).atSite (.inr i))) :
    chosen (policy m 0) x.log i = chosen (policy m 0) y.log i := by
  simp only [tag,Joint.limits,Limits.atSite,Labeling.siteOf,Feature.cut,Feature.unpack_key,
    Option.some.injEq,field] at h
  exact finTwoEquiv.symm.injective h

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
