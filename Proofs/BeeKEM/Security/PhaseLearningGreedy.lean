module

public import Proofs.BeeKEM.Security.PhaseLearningBatchMain
public import Proofs.BeeKEM.Security.CommonPackLabelSupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

variable (F : Feature m q W) (pos : 0 < B) (k : Nat)

def test (Y : Fin (n+1) → Trace m) (c : Fin n → Fin B) (i : Fin B) : Bool :=
  (F.data Y (Fin.cons i c) (Common.all m)).check k

def pick (Y : Fin (n+1) → Trace m) (c : Fin n → Fin B) : Fin B :=
  ((List.finRange B).find? (test F k Y c)).getD ⟨0,pos⟩

def label : (n : Nat) → (Fin n → Trace m) → Fin n → Fin B
  | 0,_ => Fin.elim0
  | n+1,Y =>
    let c := label n (Y ∘ Fin.succ)
    Fin.cons (pick F pos k Y c) c

def plan : Plan m q B W := ⟨pos,F,label F pos⟩

def Fits (Y : Fin n → Trace m) (c : Fin n → Fin B) : Prop :=
  (F.data Y c (Common.all m)).Clear k

def Extends (B : Nat) (pool : Set (Trace m)) : Prop :=
  ∀ n (Y : Fin (n+1) → Trace m), (∀ i, Y i ∈ pool) → ∀ c : Fin n → Fin B,
    Fits F k (Y ∘ Fin.succ) c → ∃ i, Fits F k Y (Fin.cons i c)

variable {F k} {Y : Fin (n+1) → Trace m} {c : Fin n → Fin B} {pool : Set (Trace m)}

theorem pick_fits (yes : ∃ i, Fits F k Y (Fin.cons i c)) :
    Fits F k Y (Fin.cons (pick F pos k Y c) c) := by
  obtain ⟨i,ok⟩ := yes
  have hi : test F k Y c i = true := (Labeling.check_iff _ _).mpr ok
  unfold pick
  cases h : (List.finRange B).find? (test F k Y c) with
  | none => exact (List.find?_eq_none.mp h i (List.mem_finRange i) hi).elim
  | some x => exact (Labeling.check_iff _ _).mp (show test F k Y c x = true from List.find?_some h)

theorem Extends.fits (ok : Extends F k B pool)
    (v : Fin n → Trace m) (inside : ∀ i, v i ∈ pool) :
    Fits F k v (label F pos k n v) := by
  induction n with
  | zero => exact fun i ↦ Fin.elim0 i
  | succ n ih =>
    rw [label]
    exact pick_fits pos (ok n v inside _ (ih (v ∘ Fin.succ) fun i ↦ inside i.succ))

def allowed (pool : Set (Trace m)) : Set (Trace m) := {v | v ∈ pool ∨ v.log = []}

theorem screened {u : Trace m} (yes : Game.Accept k true u → u ∈ pool) :
    screen k u ∈ allowed pool := by
  by_cases h : Game.Accept k true u
  · rw [Joint.screen_eq k h]
    exact Or.inl (yes h)
  have miss : verdict k u ≠ true := by
    simpa only [Ne,Game.Accept,verdict,Bool.and_eq_true,Cost.check_iff] using h
  exact Or.inr (by rw [screen,ite_eq_right miss])

theorem trains_of_fit (C : Plan m q B W)
    (ok : ∀ n (v : Fin n → Trace m), (∀ i, v i ∈ allowed pool) →
      Fits C.field k v (C.label k n v)) : Trains k C pool := by
  intro r v eligible
  apply (Labeling.check_iff _ k).mpr
  exact ok _ _ fun _ ↦ screened (eligible _ _)

theorem Extends.trains (ok : Extends F k B (allowed pool)) :
    Trains k (plan F pos) pool :=
  trains_of_fit _ fun _ ↦ ok.fits pos

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy
