module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDTrainingMean

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Ordinary (Pairs Flags observation runs)
open Lottery.AddressSampler (finite)
open Pack.Keyed (Policy)
open Pack (Online)
open ByKey (Audit)

open Neighborhood (Coord)

abbrev Sketch (m q B : Nat) := Bool → Option (Fin (B+1)) → Word m q

def columns (B : Nat) := 2*(B+1+1)

theorem size (m q B : Nat) :
    Fintype.card (Sketch m q B) = 2^Teach.capacity m q (columns B) 1 := by
  simp only [Sketch,Word,Coord,User,Wide.Slot,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,Fintype.card_sum,Fintype.card_option,Teach.capacity,columns,mul_one]
  rw [← pow_mul,← pow_mul]
  congr 1
  ring

variable {m q B k n : Nat} {xs : Set (Trace m)}

def accepts (k : Nat) (D : Sketch m q B) (v : Trace m) : Prop :=
  possible q k v = true ∧
  (∀ c, D false none c = false → side (observation m q) k (D true none c) v c = false) ∧
  ∃ b i, ∀ c, D false none c = true → side (observation m q) k b v c = D b (some i) c

def Accept (q k B : Nat) (Y : Fin n → Trace m) : Prop :=
  Clear q k (Set.range Y) ∧ sparse (observation m q) k (Set.range Y) B

theorem conflict {x y : Trace m} {c : Coord m q} :
    clash (observation m q) k x y c = true ↔
      side (observation m q) k false x c = true ∧ side (observation m q) k true y c = true := by
  have eq : tag 1 ((Joint.limits (observation m q) k y).atSite c) =
      tag 1 ((Joint.limits (observation m q) k x).atSite c) := by
    cases c with
    | inl u => rfl
    | inr r => rfl
  simp [clash,eq,side,and_comm]

theorem closed {D : Sketch m q B} (ok : ∀ x ∈ xs, accepts k D x) :
    Profiles (observation m q) k (B+1) xs := by
  classical
  let R := fun b x ↦ ∃ i, ∀ c, D false none c = true →
    side (observation m q) k b x c = D b (some i) c
  have hot (c) (h : relevant (observation m q) k xs c) : D false none c = true := by
    obtain ⟨x,hx,y,hy,hit⟩ := h
    obtain ⟨a,b⟩ := conflict.mp hit
    by_contra no
    have cold := Bool.eq_false_iff.mpr no
    have one := (ok x hx).2.1 c cold
    have two := (ok y hy).2.1 c cold
    cases h : D true none c
    · rw [h,a] at one
      contradiction
    rw [h,b] at two
    contradiction
  refine ⟨fun x hx ↦ (ok x hx).1,R,?_,?_⟩
  · intro x hx
    obtain ⟨b,i,h⟩ := (ok x hx).2.2
    cases b
    · exact Or.inr ⟨i,h⟩
    exact Or.inl ⟨i,h⟩
  intro b
  let f := fun x ↦ if h : R b x then h.choose else (0 : Fin (B+1))
  have val (x) (hx : R b x) (c) (hc : relevant (observation m q) k xs c) :
      side (observation m q) k b x c = D b (some (f x)) c := by
    simp only [f,dite_eq_left hx]
    exact hx.choose_spec c (hot c hc)
  refine ⟨f,fun x hx y hy eq c hc ↦ ?_⟩
  rw [val x hx.2 c hc,val y hy.2 c hc,eq]

theorem record (ok : Profiles (observation m q) k (B+1) xs) :
    ∃ D : Sketch m q B, ∀ x ∈ xs, accepts k D x := by
  classical
  obtain ⟨yes,R,split,hist⟩ := ok
  choose name same using hist
  let hot := relevant (observation m q) k xs
  let use := fun c ↦ ∃ x ∈ xs, side (observation m q) k false x c = true
  let read := fun b i c ↦ ∃ x ∈ xs, R b x ∧ name b x = i ∧
    side (observation m q) k b x c = true
  let D : Sketch m q B := fun b i c ↦ match i with
    | none => if b then decide (use c) else decide (hot c)
    | some a => decide (read b a c)
  refine ⟨D,fun x hx ↦ ⟨yes x hx,?_,?_⟩⟩
  · intro c h
    have cold : ¬hot c := of_decide_eq_false h
    change side _ _ (decide (use c)) _ _ = _
    apply Bool.eq_false_iff.mpr
    intro hit
    by_cases active : use c
    · rw [decide_eq_true active] at hit
      obtain ⟨y,hy,hyc⟩ := active
      exact cold ⟨y,hy,x,hx,conflict.mpr ⟨hyc,hit⟩⟩
    rw [decide_eq_false active] at hit
    exact active ⟨x,hx,hit⟩
  obtain ⟨b,hb⟩ : ∃ b, R b x := (split x hx).elim (fun h ↦ ⟨true,h⟩) (fun h ↦ ⟨false,h⟩)
  refine ⟨b,name b x,fun c hc ↦ ?_⟩
  apply Bool.eq_iff_iff.mpr
  change _ ↔ decide (read b (name b x) c) = true
  rw [decide_eq_true_eq]
  refine ⟨fun hit ↦ ⟨x,hx,hb,rfl,hit⟩,?_⟩
  rintro ⟨y,hy,ry,eq,hit⟩
  exact (same b y ⟨hy,ry⟩ x ⟨hx,hb⟩ eq c (of_decide_eq_true hc)).symm.trans hit

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Panel
