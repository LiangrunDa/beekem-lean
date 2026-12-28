module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredVCDIdeal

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
open Traffic.Bands.Mirror (retained_initial retained_row)

section Snapshot

variable {m q d r L : Nat}

def held (q k : Nat) (v : Trace m) (x : User m) (s : View) : Word m q
  | .inl u => decide (x = u ∧ Scan.later v.log s x (Scan.lastAdd v.log s x) < k)
  | .inr j => decide ((x,j.val+1) ∈ Scan.updates v.log ∧ j.val+1 ∈ s ∧
      Scan.issuedAfter v.log s x (j.val+1) < k)

theorem held_iff (q k : Nat) (v : Trace m) (c : Coord m q) :
    wallet q k v c = true ↔ ∃ x s, Query.compromise x s ∈ v.log ∧ held q k v x s c = true := by
  cases c with
  | inl u =>
    rw [wallet,Neighborhood.value,Sum.elim_inl,retained_initial]
    simp only [held,decide_eq_true_eq]
    exact ⟨fun ⟨s,mem,h⟩ ↦ ⟨u,s,mem,rfl,h⟩,fun ⟨_,s,mem,rfl,h⟩ ↦ ⟨s,mem,h⟩⟩
  | inr j =>
    rw [wallet,Neighborhood.value,Sum.elim_inr,retained_row]
    simp only [held,decide_eq_true_eq,Scan.mem_updates]
    exact ⟨fun ⟨x,h,s,mem,p,v⟩ ↦ ⟨x,s,mem,h,p,v⟩,fun ⟨x,s,mem,h,p,v⟩ ↦ ⟨x,h,s,mem,p,v⟩⟩

structure Schedule (m q L d r : Nat) where
  pos : 0 < L
  window : Fin L → Fin d → Fin r → Nat × Nat
  marks : Fin L → Fin d → Fin r → Word m q

namespace Schedule

variable (C : Schedule m q L d r)

def active (i : Fin L) (t : Fin d → Nat) (j : Fin d) (u : Fin r) : Prop :=
  (C.window i j u).1 ≤ t j ∧ t j < (C.window i j u).2

def state (i : Fin L) (t : Fin d → Nat) (c : Coord m q) : Bool :=
  (List.finRange d).any fun j ↦ (List.finRange r).any fun u ↦
    decide ((C.window i j u).1 ≤ t j ∧ t j < (C.window i j u).2) && C.marks i j u c

theorem state_iff (i : Fin L) (t : Fin d → Nat) (c : Coord m q) :
    C.state i t c = true ↔ ∃ j u, C.active i t j u ∧ C.marks i j u c = true := by
  simp only [state,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    decide_eq_true_eq,active]

def Follows (k : Nat) (v : Trace m) : Prop :=
  ∃ i t, (∀ x s, Query.compromise x s ∈ v.log →
      ∃ j u, C.active i t j u ∧ C.marks i j u = held q k v x s) ∧
    (∀ j u, C.active i t j u →
      ∃ x s, Query.compromise x s ∈ v.log ∧ C.marks i j u = held q k v x s)

def words : Catalog m q := fun b ↦ {w | b = false ∧ ∃ i t, w = C.state i t}

variable {C} {k : Nat} {v : Trace m}

theorem Follows.member (ok : C.Follows k v) : wallet q k v ∈ C.words false := by
  obtain ⟨i,t,left,right⟩ := ok
  refine ⟨rfl,i,t,?_⟩
  funext c
  rw [Bool.eq_iff_iff,held_iff,state_iff]
  constructor
  · rintro ⟨x,s,leak,mark⟩
    obtain ⟨j,u,used,eq⟩ := left x s leak
    exact ⟨j,u,used,by rwa [eq]⟩
  rintro ⟨j,u,used,mark⟩
  obtain ⟨x,s,leak,eq⟩ := right j u used
  exact ⟨x,s,leak,by rwa [← eq]⟩

variable (C)

theorem clocks (b : Bool) :
    Clocks (fun _ ↦ True) id (C.words b) L d (Fin r × Bool) := by
  classical
  have point (x : Word m q) : ∃ i t, x ∈ C.words b → x = C.state i t := by
    by_cases h : x ∈ C.words b
    · obtain ⟨_,i,t,h⟩ := h
      exact ⟨i,t,fun _ ↦ h⟩
    exact ⟨⟨0,C.pos⟩,fun _ ↦ 0,fun mem ↦ (h mem).elim⟩
  choose mode tick eq using point
  let test := fun i j (u : Fin r × Bool) (x : Nat) ↦
    (if u.2 then (C.window i j u.1).1 else (C.window i j u.1).2) ≤ x
  refine ⟨mode,tick,test,fun _ _ _ _ _ le h ↦ h.trans le,?_⟩
  intro x hx y hy same obs c _
  change x c = y c
  rw [eq x hx,eq y hy,Bool.eq_iff_iff,state_iff,state_iff]
  apply exists_congr
  intro j
  apply exists_congr
  intro u
  have lo := obs j (u,true)
  have hi := obs j (u,false)
  simp only [test,↓reduceIte,Bool.false_eq_true] at lo hi
  rw [active,active,lo,← not_le,← not_le,hi,same]

def capacity (L d r : Nat) := price L d (r*2)

theorem small : Small C.words (capacity L d r) := by
  intro b
  simpa only [capacity,Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] using
    (C.clocks b).history

end Schedule
end Snapshot

open Pack.Block (ideal)

variable {P : Nat → Suite} {bits m q N h L r : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (d : Nat)

def Scheduled : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ C : Schedule (m z) (q z) (L z) d (r z),
    ∀ x y, let t := ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) (x,y)
           Game.Accept k true t → C.Follows k t

def Regular (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ C : Schedule (m z) (q z) (L z) d (r z),
    (draws (S z) (m z) (q z) (h z)).real
      {x | ∃ y,
        let t := ideal k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z) (A z) (x,y)
        Game.Accept k true t ∧ ¬ C.Follows k t} ≤ err z k

variable {J hh K e S f A d} {err : Amount}

def capacity (L r : Nat → Nat) (d z : Nat) := Schedule.capacity (L z) d (r z)

theorem capacity_poly (pL : PolyBound L) (pr : PolyBound r) (d : Nat) :
    PolyBound (capacity L r d) :=
  price_poly pL (pr.mul (PolyBound.const 2)) d

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in

theorem Scheduled.full (ok : Scheduled (L := L) (r := r) hh K e f A d) :
    Full J hh K e f A (few m q (capacity L r d)) := by
  intro z k hk bound
  obtain ⟨C,yes⟩ := ok z k hk bound
  exact ⟨C.words,C.small,fun x y win _ ↦ Or.inl (yes x y win).member⟩

theorem Regular.supported (ok : Regular (L := L) (r := r) hh K e S f A d err) :
    Supported J hh K e S f A (few m q (capacity L r d)) err := by
  intro z k hk bound
  obtain ⟨C,yes⟩ := ok z k hk bound
  refine ⟨C.words,C.small,le_trans (measureReal_mono ?_) yes⟩
  intro x no
  by_contra never
  apply no
  intro y t win i
  left
  apply Schedule.Follows.member
  exact Classical.byContradiction fun bad ↦ never ⟨y,win,bad⟩

variable (bits N) (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (pL : PolyBound L) (pr : PolyBound r)

include lim pL pr

theorem Scheduled.adequate (ok : Scheduled (L := L) (r := r) hh K e f A d) :
    Adequate (base bits N pm pq) J hh K e S f A :=
  of_full bits N pm pq lim (capacity_poly pL pr d) ok.full

theorem Regular.adequate (ok : Regular (L := L) (r := r) hh K e S f A d err)
    (rare : UniformSmall (magnitude err)) : Adequate (base bits N pm pq) J hh K e S f A :=
  Input.adequate bits N pm pq lim (capacity_poly pL pr d) ok.supported rare

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD.Input
