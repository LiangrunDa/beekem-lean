module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredFair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Changes

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

open Peel.Product
open Pack (Labeling)
open Pack.Labeling (Buckets Limits)
open Neighborhood (Coord)
open Joint (limits)

variable {m q k r W : Nat} {F : Feature m q W} {v : Trace m}

def table (m q : Nat) : Buckets m q (Rows.width m q) where
  base s := (Labeling.coor s).isLeft
  bit s := some (Rows.index m q (Labeling.coor s))

def blocked (q k : Nat) (v : Trace m) :=
  Finset.univ.filter fun u : User m ↦ Labeling.permitted (q := q) k v (.inl u) = false

def distance (q k : Nat) (v : Trace m) :=
  (blocked q k v).card + (Rows.needed q v).card

theorem separated {L : Limits m q} (ok : L.Sound) : (table m q).Separated L := by
  apply Buckets.separated_of_injective _ _ ok
  intro c _
  refine ⟨Rows.index m q c,by simp [table,L.coor_site],?_⟩
  intro y eq
  exact ((Rows.index m q).injective
    (by simpa only [table,L.coor_site,Option.some.injEq] using eq)).symm

theorem changed (F : Feature m q W) (k : Nat) (v : Trace m) (c : Coord m q) :
    (limits F k v).change (table m q).base c = true ↔
      c ∈ (blocked q k v).disjSum (Rows.needed q v) := by
  cases c with
  | inl u =>
    change (!Labeling.permitted (q := q) k v (.inl u)) = true ↔ _
    simp [blocked]
  | inr j =>
    simp only [Finset.inr_mem_disjSum,Rows.needed,Finset.mem_filter,Finset.mem_univ,true_and]
    rfl

theorem marked (F : Feature m q W) (k : Nat) (v : Trace m) :
    Sparse.marked (table m q) (limits F k v) =
      ((blocked q k v).disjSum (Rows.needed q v)).image (Rows.index m q) := by
  ext i
  rw [Sparse.marked,Finset.mem_filter]
  constructor
  · rintro ⟨_,yes⟩
    obtain ⟨c,active,key⟩ := ((table m q).marked_iff _ _).mp yes
    exact Finset.mem_image.mpr ⟨c,(changed F k v c).mp active,
      by simpa only [table,Limits.coor_site,Option.some.injEq] using key⟩
  intro hi
  obtain ⟨c,active,rfl⟩ := Finset.mem_image.mp hi
  have key : (table m q).bit ((limits F k v).atSite c) = some (Rows.index m q c) := by
    simp only [table,Limits.coor_site]
  have yes := (changed F k v c).mpr active
  exact ⟨(Fraction.mem_pins ..).mpr ⟨c,Or.inl yes,key⟩,
    ((table m q).marked_iff _ _).mpr ⟨c,yes,key⟩⟩

theorem few_iff (pass : possible q k v = true) :
    Sparse.Few (table m q) (limits F k v) r ↔ distance q k v ≤ r := by
  rw [Sparse.Few,marked,Finset.card_image_of_injective _ (Rows.index m q).injective,
    Finset.card_disjSum,and_iff_right (separated ((Joint.sound_iff v).mpr (Common.clear_iff.mp pass)))]
  rfl

theorem dense (pass : possible q k v = true) (few : distance q k v ≤ r) :
    Dense (Sparse.bias (Rows.width m q)) (table m q) (limits F k v)
      (Sparse.factor (Rows.width m q) r) :=
  ((few_iff pass).mpr few).dense

def exposed (v : Trace m) := ((Scan.leaks v.log).map Prod.fst).toFinset
def issued (v : Trace m) := ((Scan.updates v.log).map Prod.snd).toFinset

theorem blocked_subset (q k : Nat) (v : Trace m) : blocked q k v ⊆ exposed v := by
  intro u hit
  by_contra h
  have allowed : Labeling.permitted (q := q) k v (.inl u) = true := by
    apply Labeling.permitted_initial.mpr
    intro s leak
    exact (h (List.mem_toFinset.mpr
      (List.mem_map.mpr ⟨(u,s),Scan.mem_leaks.mpr leak,rfl⟩))).elim
  exact Bool.false_ne_true ((Finset.mem_filter.mp hit).2.symm.trans allowed)

theorem needed_subset (q : Nat) (v : Trace m) :
    (Rows.needed q v).image (fun j ↦ j.val+1) ⊆ issued v := by
  intro i hit
  obtain ⟨j,mark,rfl⟩ := Finset.mem_image.mp hit
  obtain ⟨a,on,path⟩ := Common.least_row.mp (Finset.mem_filter.mp mark).2
  have up : IsUpdate v.log (j.val+1) := by
    rcases path.cases_tail with eq | ⟨x,_,edge⟩
    · subst j
      exact on.2
    obtain ⟨_,b,_,_,_,event,_⟩ := edge
    exact ⟨b,event⟩
  obtain ⟨x,mem⟩ := up
  exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(x,j.val+1),Scan.mem_updates.mpr mem,rfl⟩)

theorem distance_le (q k : Nat) (v : Trace m) :
    distance q k v ≤ (exposed v).card + (issued v).card := by
  apply Nat.add_le_add (Finset.card_le_card (blocked_subset q k v))
  have inj : Function.Injective (fun j : Wide.Slot q ↦ j.val+1) :=
    fun _ _ same ↦ Fin.ext (Nat.succ.inj same)
  exact (Finset.card_image_of_injective _ inj).symm.le.trans
    (Finset.card_le_card (needed_subset q v))

theorem by_count (q k : Nat) (v : Trace m) :
    distance q k v ≤ (Scan.leaks v.log).length + (Scan.updates v.log).length := by
  exact (distance_le q k v).trans (Nat.add_le_add
    ((List.toFinset_card_le _).trans_eq (List.length_map ..))
    ((List.toFinset_card_le _).trans_eq (List.length_map ..)))

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Changes
