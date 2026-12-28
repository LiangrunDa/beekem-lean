module

public import Proofs.BeeKEM.Security.PhaseLearningGreedyFirst
public import Proofs.BeeKEM.Security.PhaseLearningColorCriteria

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

open Greedy (Serves Fits)
open Pack.Labeling (two)

variable {F : Feature m q W} {pool : Set (Trace m)} {x y : Trace m}

def Share (F : Feature m q W) (k : Nat) (x y : Trace m) : Prop :=
  ∃ D : Online m q 1, Serves F k D 0 x ∧ Serves F k D 0 y

def edge (F : Feature m q W) (k : Nat) (x y : Trace m) : Bool :=
  !(F.data (two x y) (fun _ ↦ (0 : Fin 1)) (Common.all m)).check k

def copy (D : Online m q B) (i : Fin B) (t : Nat) : Online m q t :=
  ⟨fun _ ↦ D.initial i,fun _ ↦ D.read i⟩

theorem share_of_serves {D : Online m q B} {i : Fin B}
    (a : Serves F k D i x) (b : Serves F k D i y) : Share F k x y :=
  ⟨copy D i 1,a,b⟩

theorem Share.symm (h : Share F k x y) : Share F k y x := by
  obtain ⟨D,a,b⟩ := h
  exact ⟨D,b,a⟩

theorem share_self_iff : Share F k x x ↔ Possible q k x := by
  constructor
  · rintro ⟨D,a,_⟩
    exact ⟨_,a⟩
  rintro ⟨M,ok⟩
  exact ⟨⟨fun _ ↦ M.initial,fun _ i _ ↦ M.row i⟩,ok,ok⟩

theorem edge_false : edge F k x y = false ↔ Share F k x y := by
  rw [edge,Bool.not_eq_false',Labeling.check_iff,Labeling.clear_iff]
  constructor
  · rintro ⟨D,h⟩
    exact ⟨D,h 0,h 1⟩
  rintro ⟨D,a,b⟩
  refine ⟨D,fun i ↦ ?_⟩
  change Serves F k D 0 (two x y i)
  unfold two
  split
  · exact a
  · exact b

theorem edge_true : edge F k x y = true ↔ ¬Share F k x y := by
  rw [← edge_false,Bool.not_eq_false]

theorem edge_symm (F : Feature m q W) (k : Nat) (x y : Trace m) :
    edge F k x y = edge F k y x := by
  rw [Bool.eq_iff_iff,edge_true,edge_true]
  exact not_congr ⟨Share.symm,Share.symm⟩

def Helly (F : Feature m q W) (k : Nat) (pool : Set (Trace m)) : Prop :=
  ∀ s : Set (Trace m), s ⊆ pool → (∀ x ∈ s, ∀ y ∈ s, Share F k x y) →
    ∃ D : Online m q 1, ∀ x ∈ s, Serves F k D 0 x

theorem helly_of_keeps (ok : Joint.Keeps F pool) : Helly F k pool := by
  intro s sub pair
  let S := Joint.cohort F s
  have localKeep : Joint.Keeps F s := fun a ha b hb ↦ ok _ (sub ha) _ (sub hb)
  have coherent : S.Coherent := localKeep.cut.recolor (fun _ ↦ (0 : Fin 1))
  have yes : S.Clear k := by
    apply coherent.two_iff.mpr
    intro a b _
    obtain ⟨D,l,r⟩ := pair _ a.2 _ b.2
    apply (Labeling.check_iff _ k).mpr
    apply Labeling.Covers.clear (D := D)
    intro i
    change Serves F k D 0 (two a b i).val
    unfold two
    split
    · exact l
    · exact r
  exact ⟨_,fun x hx ↦ yes.covers ⟨x,hx⟩⟩

theorem Helly.allowed (ok : Helly F k pool) : Helly F k (Greedy.allowed pool) := by
  intro s sub pair
  obtain ⟨D,serves⟩ := ok (s ∩ pool) Set.inter_subset_right
    (fun x hx y hy ↦ pair x hx.1 y hy.1)
  refine ⟨D,?_⟩
  intro x hx
  rcases sub hx with valid | empty
  · exact serves x ⟨hx,valid⟩
  exact Joint.empty_valid empty _

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit
