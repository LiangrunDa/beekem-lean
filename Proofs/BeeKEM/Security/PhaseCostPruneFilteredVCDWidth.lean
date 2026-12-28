module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDMatching
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDSnapshots

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Pack.Block (ideal)

section Numbers

variable {m q N k B : Nat} {J : Partition (q+1) N} {xs : Set (Trace m)}

def Width (J : Partition (q+1) N) (k : Nat) (xs : Set (Trace m)) (B : Nat) : Prop :=
  ∀ n, ∀ (Y : Fin n → Trace m) (cut : Fin n → Fin N),
    (∀ i, Y i ∈ xs) → Function.Injective (fun i ↦ wallet q k (Y i)) →
    Function.Injective (fun i ↦ demand q (J.left (cut i)) (J.right (cut i)) (Y i)) → n ≤ B

theorem Width.thin (ok : Width J k xs B) : Thin (connection J k xs) B := by
  intro s f inj edge
  have obs (x : s) : ∃ v ∈ xs, ∃ i, wallet q k v = x.val ∧
      demand q (J.left i) (J.right i) v = f x.val :=
    edge _ x.2
  choose Y mem cut eq using obs
  let e := (Fintype.equivFin s).symm
  rw [← Fintype.card_coe]
  refine ok _ (fun i ↦ Y (e i)) (fun i ↦ cut (e i)) (fun i ↦ mem _) ?_ ?_
  · intro i j same
    exact e.injective (Subtype.ext ((eq _).1.symm.trans (same.trans (eq _).1)))
  intro i j same
  apply e.injective
  apply Subtype.ext
  exact inj (e i).2 (e j).2 ((eq _).2.symm.trans (same.trans (eq _).2))

theorem Thin.width (ok : Thin (connection J k xs) B) : Width J k xs B := by
  classical
  intro n Y cut mem left right
  let x := fun i ↦ wallet q k (Y i)
  let y := fun i ↦ demand q (J.left (cut i)) (J.right (cut i)) (Y i)
  let f : Word m q → Word m q := fun a ↦
    if h : ∃ i, x i = a then y h.choose else fun _ ↦ false
  have eq (i) : f (x i) = y i := by
    have h : ∃ j, x j = x i := ⟨i,rfl⟩
    simp only [f,dite_eq_left h]
    exact congrArg y (left h.choose_spec)
  have size : (Finset.univ.image x).card = n := by
    rw [Finset.card_image_of_injective _ left,Finset.card_univ,Fintype.card_fin]
  refine size.ge.trans (ok _ f ?_ ?_)
  · intro a ha b hb same
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hb
    exact congrArg x (right ((eq i).symm.trans (same.trans (eq j))))
  intro a ha
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp ha
  exact ⟨Y i,mem _,cut i,rfl,(eq _).symm⟩

theorem width_iff : Width J k xs B ↔ Thin (connection J k xs) B := ⟨Width.thin,Thin.width⟩

theorem Width.catalog (ok : Width J k xs B) :
    ∃ T : Catalog m q, Small T (B+1) ∧ ∀ v ∈ xs, Covered J k T v :=
  thin_covers ok.thin

end Numbers

variable {P : Nat → Suite} {bits m q N B h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def traces (z k : Nat) (outside : Set (Draw (P z) (m z) (q z) (h z))) :
    Set (Trace (m z)) :=
  {v | Game.Accept k true v ∧ ∃ x ∉ outside, ∃ y,
    v = ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) (x,y)}

def Manageable : Prop :=
  ∃ B err, PolyBound B ∧ UniformSmall (magnitude err) ∧
    ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ outside,
      (draws (S z) (m z) (q z) (h z)).real outside ≤ err z k ∧
      Width (J z) k (traces hh K e f A z k outside) (B z)

def Bounded : Prop :=
  ∃ B, PolyBound B ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
    Width (J z) k (traces hh K e f A z k ∅) (B z)

variable {J hh K e S f A}

theorem Bounded.manageable (h : Bounded J hh K e f A) : Manageable J hh K e S f A := by
  obtain ⟨B,p,good⟩ := h
  exact ⟨B,_,p,Teach.no_exceptions,fun z k lo up ↦ ⟨∅,measureReal_empty.le,good z k lo up⟩⟩

theorem manageable_iff :
    Manageable J hh K e S f A ↔
    ∃ B err, PolyBound B ∧ UniformSmall (magnitude err) ∧
      Supported J hh K e S f A (few m q B) err := by
  constructor
  · rintro ⟨B,err,pB,rare,test⟩
    refine ⟨_,err,pB.add (PolyBound.const 1),rare,?_⟩
    intro z k lo up
    obtain ⟨E,small,good⟩ := test z k lo up
    obtain ⟨T,profile,cover⟩ := good.catalog
    refine ⟨T,profile,le_trans (measureReal_mono ?_) small⟩
    intro x fail
    by_contra inside
    exact fail (fun y win ↦ cover _ ⟨win,x,inside,y,rfl⟩)
  rintro ⟨B,err,pB,rare,support⟩
  refine ⟨_,err,pB.add pB,rare,?_⟩
  intro z k lo up
  obtain ⟨T,plan,small⟩ := support z k lo up
  refine ⟨_,small,Thin.width (Small.thin plan ?_)⟩
  rintro _ ⟨win,x,inside,y,rfl⟩
  exact (Classical.not_not.mp inside) y win

variable (bits N) (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
include lim

theorem Manageable.adequate (test : Manageable J hh K e S f A) :
    Adequate (base bits N pm pq) J hh K e S f A := by
  obtain ⟨_,_,pB,rare,support⟩ := manageable_iff.mp test
  exact Input.adequate bits N pm pq lim pB support rare

theorem Bounded.adequate (test : Bounded J hh K e f A) :
    Adequate (base bits N pm pq) J hh K e S f A :=
  Manageable.adequate bits N pm pq lim test.manageable

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
