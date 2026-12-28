module

public import Proofs.BeeKEM.Security.PhaseTrafficScanFilteredRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

namespace Intervals
open Timing
open Frontier (users)
open Bands.Mirror (minimum)
open Oracle.RandomBits (SameTraining)
open Learning.Joint (outputs)
open Phase.Auto (Cuts)

open Bands.Mirror hiding rank
open Neighborhood (Sub)
variable {m q k lo hi r : Nat} {v t : Transcript (User m)}
    {qs ys : List (Query (User m))} {i : Wide.Slot q} {X Y : Mask m q}

namespace Breaks

variable {g : DAG} {x : User m} {j u : Wide.Slot q} {d : Nat}

def Adjacent (qs : List (Query (User m))) (x : User m) (u j : Wide.Slot q) : Prop :=
  Query.update x (u.val+1) ∈ qs ∧ Query.update x (j.val+1) ∈ qs ∧ u < j ∧
    ∀ l : Wide.Slot q, Query.update x (l.val+1) ∈ qs → l < j → l ≤ u

def EarlierLeak (qs : List (Query (User m))) (k : Nat) (x : User m)
    (u j : Wide.Slot q) : Prop :=
  ∃ i ≤ u, Query.update x (i.val+1) ∈ qs ∧ ∃ s, Query.compromise x s ∈ qs ∧
    i.val+1 ∈ s ∧ Scan.issuedAfter qs s x (i.val+1) < k ∧ j.val+1 ∉ s

def Cut (g : DAG) (qs : List (Query (User m))) (k : Nat) (X : Mask m q)
    (x : User m) (j : Wide.Slot q) : Prop :=
  X.row j = true ∧ ∃ u, Adjacent qs x u j ∧ EarlierLeak qs k x u j ∧
    X.row u = false ∧ ¬ RosterDepends g qs j u

def lastBand (qs : List (Query (User m))) (X Y : Mask m q) (x : User m) :=
  if owned qs Y x = ∅ then 0 else (owned qs X x).card

def before (qs : List (Query (User m))) (X : Mask m q) (x : User m) (j : Wide.Slot q) :=
  ((owned qs X x).filter (· < j)).card

theorem next (hi : Bands.Mirror.rank qs X x i ≠ (owned qs X x).card) :
    ∃ j ∈ owned qs X x, i < j ∧
      (∀ l ∈ owned qs X x, i < l → j ≤ l) ∧
      Bands.Mirror.rank qs X x i = before qs X x j := by
  let S := (owned qs X x).filter (i < ·)
  have any : S.Nonempty := by
    by_contra empty
    apply hi
    have le : ∀ l ∈ owned qs X x, l ≤ i :=
      fun l h ↦ le_of_not_gt fun bad ↦ empty ⟨l,Finset.mem_filter.mpr ⟨h,bad⟩⟩
    rw [Bands.Mirror.rank,Finset.filter_true_of_mem le]
  let j := S.min' any
  have hj : j ∈ owned qs X x ∧ i < j := Finset.mem_filter.mp (S.min'_mem any)
  have least : ∀ l ∈ owned qs X x, i < l → j ≤ l :=
    fun l h lt ↦ S.min'_le _ (Finset.mem_filter.mpr ⟨h,lt⟩)
  refine ⟨j,hj.1,hj.2,least,?_⟩
  apply congrArg Finset.card
  ext l
  rw [Finset.mem_filter,Finset.mem_filter]
  exact ⟨fun h ↦ ⟨h.1,h.2.trans_lt hj.2⟩,fun h ↦
    ⟨h.1,le_of_not_gt fun lt ↦ h.2.not_ge (least l h.1 lt)⟩⟩

theorem previous (up : Query.update x (i.val+1) ∈ qs)
    (rot : Query.update x (j.val+1) ∈ qs) (lt : i < j) :
    ∃ u, i ≤ u ∧ Adjacent qs x u j := by
  let S := Finset.univ.filter fun a : Wide.Slot q ↦ a < j ∧ (x,a.val+1) ∈ Scan.updates qs
  have mem (a : Wide.Slot q) : a ∈ S ↔ a < j ∧ Query.update x (a.val+1) ∈ qs := by
    simp only [S,Finset.mem_filter,Finset.mem_univ,true_and,Scan.mem_updates]
  have h := (mem i).mpr ⟨lt,up⟩
  have any : S.Nonempty := ⟨i,h⟩
  obtain ⟨prior,issued⟩ := (mem _).mp (S.max'_mem any)
  exact ⟨_,S.le_max' _ h,issued,rot,prior,fun a hit le ↦
    S.le_max' a ((mem a).mpr ⟨le,hit⟩)⟩

theorem charge (log : Actual g qs) (roster : X.Rostered g qs) (wallet : X.OutsideWallet qs k)
    (h : (x,d) ∈ labels qs (retained q k qs) X)
    (ne : d ≠ lastBand qs X (retained q k qs) x) :
    ∃ j, Cut g qs k X x j ∧ d = before qs X x j := by
  rcases mem_classes.mp (mem_labels.mp h) with ⟨i,mem,rfl⟩ | ⟨none,_,rfl⟩
  · rw [lastBand,ite_eq_right (Finset.ne_empty_iff_nonempty.mpr ⟨i,mem⟩)] at ne
    obtain ⟨j,hj,lt,minimal,eq⟩ := next ne
    obtain ⟨retired,old⟩ := mem_owned.mp mem
    obtain ⟨needed,new⟩ := mem_owned.mp hj
    obtain ⟨u,le,adj⟩ := previous old new lt
    have free : X.row u = false := by
      apply Bool.eq_false_iff.mpr
      intro marked
      rcases le.eq_or_lt with rfl | less
      · have bad := (wallet_iff.mp wallet).2 i marked
        simp [Bands.Mirror.flip,retired] at bad
      · exact adj.2.2.1.not_ge (minimal u (mem_owned.mpr ⟨marked,adj.1⟩) less)
    refine ⟨j,⟨needed,u,adj,?_,free,?_⟩,eq⟩
    · obtain ⟨v,rv,s,leak,seen,small⟩ := retained_row.mp retired
      obtain rfl := log.unique _ (Nat.succ_pos _) x v old rv
      refine ⟨i,le,old,s,leak,seen,small,fun later ↦ small.not_ge ?_⟩
      exact ((wallet x s leak).2 j needed later new).trans
        (Scan.issuedAfter_antitone (Nat.succ_le_succ lt.le))
    · intro path
      have bad := roster.row needed path
      simp [free] at bad
  exact (ne (by simp [lastBand,none])).elim

theorem total (log : Actual g qs) (roster : X.Rostered g qs) (wallet : X.OutsideWallet qs k)
    (E : Finset (User m × Wide.Slot q))
    (cover : ∀ x j, Cut g qs k X x j → (x,j) ∈ E) :
    (labels qs (retained q k qs) X).card ≤ (users qs).card + E.card := by
  let a := fun x ↦ (x,lastBand qs X (retained q k qs) x)
  let b := fun p : User m × Wide.Slot q ↦ (p.1,before qs X p.1 p.2)
  have sub : labels qs (retained q k qs) X ⊆ (users qs).image a ∪ E.image b := by
    rintro ⟨x,d⟩ hit
    apply Finset.mem_union.mpr
    by_cases last : d = lastBand qs X (retained q k qs) x
    · exact .inl (Finset.mem_image.mpr ⟨x,Count.has_owner log hit,Prod.ext rfl last.symm⟩)
    obtain ⟨j,cut,eq⟩ := charge log roster wallet hit last
    exact .inr (Finset.mem_image.mpr ⟨(x,j),cover x j cut,Prod.ext rfl eq.symm⟩)
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

theorem demand_le (log : Actual t.dag t.log)
    (wallet : (rosterLeast t.dag t.log i).OutsideWallet t.log k)
    (E : Finset (User m × Wide.Slot q))
    (cover : ∀ x j, Cut t.dag t.log k (rosterLeast t.dag t.log i) x j → (x,j) ∈ E) :
    demand k t i ≤ (users t.log).card + E.card :=
  min_le_of_right_le (total log (rosterLeast_rostered _ _ _) wallet E cover)

def Budget (r k : Nat) (t : Transcript (User m)) (i : Wide.Slot q) : Prop :=
  ∃ E : Finset (User m × Wide.Slot q), (users t.log).card + E.card ≤ r ∧
    ∀ x u j, Adjacent t.log x u j → EarlierLeak t.log k x u j →
      RosterDepends t.dag t.log i j → RosterDepends t.dag t.log i u ∨ (x,j) ∈ E

theorem Budget.short (ok : Budget r k t i) (log : Actual t.dag t.log) : Short r k t i := by
  obtain ⟨E,small,paid⟩ := ok
  intro wallet _
  refine (demand_le log wallet E ?_).trans small
  rintro x j ⟨on,u,adj,leak,off,_⟩
  exact (paid x u j adj leak (rosterLeast_row.mp on)).resolve_left fun path ↦
    Bool.false_ne_true (off.symm.trans (rosterLeast_row.mpr path))

theorem Budget.empty (small : (users t.log).card ≤ r)
    (inherit : ∀ x u j, Adjacent t.log x u j → EarlierLeak t.log k x u j →
      RosterDepends t.dag t.log i j → RosterDepends t.dag t.log j u) :
    Budget r k t i := by
  refine ⟨∅,by simpa using small,?_⟩
  exact fun x u j prior leak h ↦ .inl (h.trans (inherit x u j prior leak h))

end Breaks

end Intervals

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
