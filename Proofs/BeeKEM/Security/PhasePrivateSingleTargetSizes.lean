module

public import Proofs.BeeKEM.Security.PhasePrivateSingleTargetActive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select
open Lottery.Retry (mean)
open Wide.Select.Meter (Actor)
open Cost (Tick)
open Residual (Amount magnitude)
open Oracle.RandomBits (clipped)
open Learning.BatchFit.Prune.Sampling (Setup)
open Window
open Window.Sampler.Bucket (half up down half_poly)

open Wide.Select.Common.Pack
open Agreement (Backend resulting)

open Agreement.Observe (nodes nodes_step)

variable {U : Type} {j : Nat} {s : Syntax.State U}

structure Sizes (s : Syntax.State U) (j : Nat) : Prop where
  card : (nodes s).card ≤ j
  span : ∀ i ∈ nodes s, 0 < i ∧ i ≤ j

theorem empty : Sizes (U := U) none 0 := ⟨le_rfl,by simp [nodes]⟩

theorem Sizes.incr (ok : Sizes s j) :
    ∀ i ∈ insert (nextId (nodes s)) (nodes s), 0 < i ∧ i ≤ j + 1 := by
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl | old
  · exact ⟨Nat.succ_pos _,Nat.succ_le_succ (Finset.sup_le fun a ha ↦ (ok.span a ha).2)⟩
  · have h := ok.span i old
    exact ⟨h.1,h.2.trans (Nat.le_succ _)⟩

variable [DecidableEq U]

theorem nodes_sub (s : Syntax.State U) (r : Request U) :
    nodes (Syntax.step s r).state ⊆ insert (nextId (nodes s)) (nodes s) := by
  cases r with
  | create _ xs =>
    cases xs <;> cases s <;> exact Finset.subset_insert _ _
  | add | remove | update =>
    cases s with
    | none => exact Finset.subset_insert _ _
    | some g =>
      rw [Syntax.step,Syntax.ordinary] <;> try (intros; contradiction)
      split
      · exact Finset.Subset.refl _
      · exact Finset.subset_insert _ _
  | deliver u c x =>
    cases s with
    | none => exact Finset.subset_insert _ _
    | some g =>
      rw [Syntax.step,Syntax.ordinary,Public.Group.deliver] <;> try (intros; contradiction)
      split
      · exact Finset.subset_insert _ _
      split
      · split <;> exact Finset.subset_insert _ _
      · exact Finset.subset_insert _ _
  | _ => exact Finset.subset_insert _ _

theorem Sizes.step (ok : Sizes s j) (r : Request U) : Sizes (Syntax.step s r).state (j+1) :=
  ⟨(nodes_step s r).trans (Nat.succ_le_succ ok.card),fun i h ↦ ok.incr i (nodes_sub s r h)⟩

theorem ctr {P : Suite} (g : Public.Group U P) (u : U) {c i : Nat}
    (idx : g.index u c = some i) : 0 < c ∧ c ≤ g.seen.card+1 := by
  rw [Public.Group.index] at idx
  split at idx
  next le =>
    have lt := (List.getElem?_eq_some_iff.mp idx).choose
    have used : (g.sent u).length ≤ g.seen.card := by
      rw [Public.Group.sent,List.length_reverse,Finset.length_sort]
      exact Finset.card_filter_le _ _
    have small : g.base u ≤ 1 := by
      rw [Public.Group.base]
      split <;> decide
    omega
  next => contradiction

def op (s : Syntax.State U) (u : U) (c : Nat) :=
  (Syntax.step s (.challenge u c)).op

theorem limited {v : ViewState U} {u : U} {c : Nat} (ok : Sizes v.1 j)
    (yes : allow v (.challenge u c) = true) :
    0 < c ∧ c ≤ j+1 ∧ 0 < op v.1 u c ∧ op v.1 u c ≤ j := by
  rw [allow,Public.read] at yes
  split at yes
  · contradiction
  rcases v with ⟨_|g,spent⟩
  · contradiction
  change (g.root u c).isSome = true at yes
  rw [Public.Group.root] at yes
  cases e : g.index u c with
  | none => rw [e] at yes; contradiction
  | some i =>
    rw [e,Option.bind_some] at yes
    split at yes
    next good =>
      have co := ctr g u e
      change 0 < c ∧ c ≤ j+1 ∧ 0 < (g.index u c).getD 0 ∧ (g.index u c).getD 0 ≤ j
      rw [e]
      exact ⟨co.1,co.2.trans (Nat.succ_le_succ ok.card),ok.span i good.1⟩
    next => contradiction

end Proofs.BeeKEM.Security.Live.Phase.Private.Single.Target
