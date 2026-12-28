module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDWidth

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

open Neighborhood (Coord)

section Projection

variable {m q k B W : Nat} {F : Feature m q W} {xs : Set (Trace m)}
    {R R' : Word m q → Word m q → Prop} {s t : Coord m q → Prop}

noncomputable def restrict (s : Coord m q → Prop) (v : Word m q) : Word m q := by
  classical
  exact fun c ↦ if s c then v c else false

def project (s : Coord m q → Prop) (R : Word m q → Word m q → Prop)
    (x y : Word m q) : Prop :=
  ∃ a b, R a b ∧ restrict s a = x ∧ restrict s b = y

theorem agree {x y : Word m q} :
    restrict s x = restrict s y ↔ ∀ c, s c → x c = y c := by
  classical
  constructor
  · intro eq c hc
    simpa [restrict,hc] using congrFun eq c
  intro eq
  funext c
  by_cases h : s c
  · simp [restrict,h,eq c h]
  simp [restrict,h]

theorem Thin.subset (h : Thin R B) (sub : ∀ x y, R' x y → R x y) : Thin R' B :=
  fun a f inj all ↦ h a f inj (fun x hx ↦ sub _ _ (all x hx))

theorem Thin.shrink (h : Thin R B) (s : Coord m q → Prop) :
    Thin (project s R) B := by
  classical
  obtain ⟨l,r,all,le⟩ := h.cover
  refine CoveredBy.thin (s := l.image (restrict s)) (t := r.image (restrict s)) ?_
    ((Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans le)
  rintro _ _ ⟨x,y,mem,rfl,rfl⟩
  exact (all x y mem).imp (Finset.mem_image_of_mem _) (Finset.mem_image_of_mem _)

theorem Thin.fewer (h : Thin (project s R) B) (sub : ∀ x y, R' x y → R x y)
    (imp : ∀ c, t c → s c) : Thin (project t R') B := by
  apply (h.shrink t).subset
  rintro _ _ ⟨x,y,mem,rfl,rfl⟩
  have eq (x : Word m q) : restrict t (restrict s x) = restrict t x :=
    agree.mpr fun c hc ↦ by simp [restrict,imp c hc]
  exact ⟨_,_,⟨x,y,sub _ _ mem,rfl,rfl⟩,eq x,eq y⟩

def paired (F : Feature m q W) (k : Nat) (xs : Set (Trace m))
    (x y : Word m q) : Prop :=
  ∃ v ∈ xs, side F k false v = x ∧ side F k true v = y

def sparse (F : Feature m q W) (k : Nat) (xs : Set (Trace m)) (B : Nat) : Prop :=
  Thin (project (relevant F k xs) (paired F k xs)) B

theorem to_profiles (ok : sparse F k xs B) (yes : Clear q k xs) : Profiles F k (B+1) xs := by
  obtain ⟨l,r,all,le⟩ := Thin.cover ok
  let T := fun b : Bool ↦ if b then r else l
  let f := fun b v ↦ restrict (relevant F k xs) (side F k b v)
  refine ⟨yes, fun b v ↦ f b v ∈ T b, fun v hv ↦ ?_, fun b ↦ ?_⟩
  · exact (all _ _ ⟨_,_,⟨v,hv,rfl,rfl⟩,rfl,rfl⟩).symm
  have bound : (T b).card ≤ B := by cases b <;> simp only [T,Bool.false_eq_true,↓reduceIte] <;> omega
  obtain ⟨name,h⟩ := history_of_finset (T b) bound
  refine ⟨fun v ↦ name (f b v),fun x hx y hy eq ↦ agree.mp ?_⟩
  exact funext fun c ↦ h _ hx.2 _ hy.2 eq c trivial

theorem to_sparse (ok : Profiles F k B xs) : sparse F k xs (B+B) := by
  classical
  obtain ⟨_,R,all,hist⟩ := ok
  let T : Catalog m q := fun b ↦ {a | ∃ v ∈ xs, R b v ∧ restrict (relevant F k xs) (side F k b v) = a}
  have small : Small T B := by
    intro b
    obtain ⟨name,eq⟩ := hist b
    have card (a : T b) : ∃ v ∈ xs, R b v ∧ restrict (relevant F k xs) (side F k b v) = a.val :=
      a.2
    choose v mem hit matchV using card
    refine ⟨fun a ↦ if h : a ∈ T b then name (v ⟨a,h⟩) else
      name ⟨⟨fun _ ↦ ∅,by simp,by simp⟩,[],false,false⟩,?_⟩
    intro x hx y hy same c _
    simp only [dite_eq_left hx,dite_eq_left hy] at same
    have ex : x = y := (matchV ⟨x,hx⟩).symm.trans
      ((agree.mpr (eq _ ⟨mem _,hit _⟩ _ ⟨mem _,hit _⟩ same)).trans (matchV ⟨y,hy⟩))
    exact congrFun ex c
  obtain ⟨l,left,a⟩ := small.card false
  obtain ⟨r,right,b⟩ := small.card true
  refine CoveredBy.thin (s := l) (t := r) ?_ (Nat.add_le_add a b)
  rintro _ _ ⟨_,_,⟨v,hv,rfl,rfl⟩,rfl,rfl⟩
  rw [left,right]
  exact (all _ hv).symm.imp (fun h ↦ ⟨v,hv,h,rfl⟩) (fun h ↦ ⟨v,hv,h,rfl⟩)

end Projection

variable {P : Nat → Suite} {bits m q N B W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (F : Fields bits m q N W)

def measured (B : Nat → Nat) : Tasks.Task bits m q N :=
  fun z k u xs ↦ Clear (q z) k xs ∧ sparse (F z k u) k xs (B z)

def Effective : Prop :=
  ∃ B err, PolyBound B ∧ UniformSmall (magnitude err) ∧
    Tasks.Supported J hh K e S f A (measured F B) err

variable {J hh K e S f A F}

theorem effective_iff :
    Effective J hh K e S f A F ↔ Fits J hh K e S f A F := by
  constructor
  · rintro ⟨_,err,p,rare,h⟩
    refine ⟨_,err,p.add (PolyBound.const 1),rare,VCD.lift h ?_⟩
    rintro z k u xs ⟨yes,bound⟩
    exact to_profiles bound yes
  rintro ⟨_,err,p,rare,h⟩
  refine ⟨_,err,p.add p,rare,VCD.lift h ?_⟩
  intro z k u xs good
  exact ⟨good.1,to_sparse good⟩

theorem Effective.adequate (V : Programs F) (pm : PolyBound m) (pq : PolyBound q)
    (pW : PolyBound W) (ready : Greedy.Meter.Ready V)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (test : Effective J hh K e S f A F) :
    Adequate (VCD.base V pm pq pW ready) J hh K e S f A :=
  Fits.adequate V pm pq pW ready lim (effective_iff.mp test)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
