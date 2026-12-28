module

public import Proofs.BeeKEM.Security.PhaseLearningPrunePeelMixed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Rows

open IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Labeling (Limits Site Buckets)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open Joint (limits)
open Neighborhood (value)

variable {m q k r W : Nat} {F : Feature m q W} {v : Trace m}

def width (m q : Nat) := m+1+(q+1)

def index (m q : Nat) : Coord m q ≃ Fin (width m q) := finSumFinEquiv

def table (m q : Nat) : Buckets m q (width m q) where
  base _ := false
  bit s := some (index m q (Labeling.coor s))

def fair (m q : Nat) (i : Fin (width m q)) : Bool :=
  ((index m q).symm i).isLeft

theorem fair_user (u : User m) : fair m q (index m q (.inl u)) = true := by
  simp [fair]

theorem fair_row (j : Wide.Slot q) : fair m q (index m q (.inr j)) = false := by
  simp [fair]

theorem separated {L : Limits m q} (ok : L.Sound) : (table m q).Separated L := by
  intro c change
  have lo : L.low c = true := change
  refine ⟨index m q c, ?_,?_⟩
  · simp [table,L.coor_site]
  intro y same keep
  have eq : y = c := by simpa [table,L.coor_site] using same
  subst y
  have conflict : !(L.high c) = true := keep
  simp [ok c lo] at conflict

theorem users (S : Finset (Fin (width m q))) :
    (Mixed.first (fair m q) S).card ≤ m+1 := by
  let f : User m → Fin (width m q) := fun u ↦ index m q (.inl u)
  have sub : Mixed.first (fair m q) S ⊆ Finset.univ.image f := by
    intro i hi
    have h := (Finset.mem_filter.mp hi).2
    let c := (index m q).symm i
    have back : index m q c = i := Equiv.apply_symm_apply _ _
    change c.isLeft = true at h
    revert h back
    cases c <;> intro back h
    case inl u => exact Finset.mem_image.mpr ⟨u,Finset.mem_univ _,back⟩
    case inr => contradiction
  exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans_eq (by simp [User]))

def needed (q : Nat) (v : Trace m) :=
  Finset.univ.filter fun i : Wide.Slot q ↦ (Common.least q (Common.all m) v).row i = true

theorem rows (L : Limits m q) :
    ((Mixed.rest (fair m q) (Fraction.pins (table m q) L)).filter
      (fun i ↦ (table m q).marked L i = true)).card ≤
      (Finset.univ.filter fun j : Wide.Slot q ↦ L.low (.inr j) = true).card := by
  let S := Finset.univ.filter fun j : Wide.Slot q ↦ L.low (.inr j) = true
  let f : Wide.Slot q → Fin (width m q) := fun i ↦ index m q (.inr i)
  refine (Finset.card_le_card (t := S.image f) ?_).trans Finset.card_image_le
  intro i hi
  obtain ⟨rest,yes⟩ := Finset.mem_filter.mp hi
  have cold := (Finset.mem_filter.mp rest).2
  obtain ⟨c,req,atC⟩ := ((table m q).marked_iff L i).mp yes
  have eq : index m q c = i := by simpa only [table,L.coor_site,Option.some.injEq] using atC
  cases c with
  | inl u => exact (cold (eq ▸ fair_user u)).elim
  | inr j => exact Finset.mem_image.mpr ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,req⟩,eq⟩

theorem few (possible : Possible q k v) (small : (needed q v).card ≤ r) :
    Mixed.Few (fair m q) (table m q) (limits F k v) (m+1) r :=
  ⟨separated ((Joint.sound_iff v).mpr possible),users _,(rows _).trans small⟩

def factor (m q r : Nat) := Mixed.factor (width m q) (m+1) r

theorem dense (possible : Possible q k v) (small : (needed q v).card ≤ r) :
    Dense (Mixed.odds (fair m q)) (table m q) (limits F k v) (factor m q r) :=
  (few possible small).dense le_rfl

theorem positive (m q r : Nat) : 0 < factor m q r := Mixed.pos ..

theorem width_poly {m q : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q) :
    PolyBound (fun z ↦ width (m z) (q z)) :=
  (pm.add (PolyBound.const 1)).add (pq.add (PolyBound.const 1))

theorem factor_poly (M : Nat) {q : Nat → Nat} (pq : PolyBound q) (r : Nat) :
    PolyBound (fun z ↦ factor M (q z) r) :=
  Mixed.poly (width_poly (PolyBound.const M) pq) (PolyBound.const (2^(M+1))) r

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Peel.Product.Rows
