module

public import Proofs.BeeKEM.Security.PhaseTrafficScanSecure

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

namespace Count
open Timing hiding rank
open Frontier (users)
open Bands.Mirror

variable {m q k e d : Nat} {x : User m} {s : View} {i j : Wide.Slot q}
    {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {X : Mask m q} {use : Common.Access m}

def owner : Query (User m) → Option (User m × Nat)
  | .add _ x e | .update x e => some (x,e)
  | _ => none

def issues (qs : List (Query (User m))) := (qs.filterMap owner).toFinset

theorem issue (h : e ∈ Scan.personalEvents qs s x) : (x,e) ∈ issues qs := by
  apply List.mem_toFinset.mpr
  apply List.mem_filterMap.mpr
  rcases (Scan.mem_personalEvents.mp h).2 with ⟨a,up⟩ | up <;> exact ⟨_,up,rfl⟩

theorem issues_bound : (issues qs).card ≤ qs.length :=
  (List.toFinset_card_le _).trans (List.length_filterMap_le _ _)

def band (qs : List (Query (User m))) (X : Mask m q) (event : User m × Nat) :=
  (event.1, ((owned qs X event.1).filter fun j ↦ j.val+1 ≤ event.2).card)

theorem band_at (qs : List (Query (User m))) (X : Mask m q) (x : User m) (i : Wide.Slot q) :
    band qs X (x,i.val+1) = (x,rank qs X x i) := by
  simp only [band,rank,Nat.succ_le_succ_iff]
  rfl

theorem band_eq (time : Timeline g qs)
    (wallet : X.OutsideWallet qs k)
    (leak : Query.compromise x s ∈ qs)
    (few : Scan.issuedAfter qs s x (i.val+1) < k)
    (present : e ∈ s)
    (last : ∀ j ∈ owned qs X x, j ≤ i → j.val+1 ≤ e) :
    band qs X (x,e) = (x,rank qs X x i) := by
  obtain ⟨_,_,_,cut⟩ := time.locate leak
  unfold band rank
  refine congrArg (Prod.mk x) (congrArg Finset.card ?_)
  ext j
  rw [Finset.mem_filter,Finset.mem_filter]
  refine ⟨fun h ↦ ⟨h.1,?_⟩,fun h ↦ ⟨h.1,last _ h.1 h.2⟩⟩
  by_contra! lt
  obtain ⟨yes,up⟩ := mem_owned.mp h.1
  have seen := (cut.seen_iff (Nat.succ_pos _) up).mpr (h.2.trans_lt (cut.inside _ present))
  exact few.not_ge (((wallet x s leak).2 j yes seen up).trans
    (Scan.issuedAfter_antitone (Nat.succ_le_succ lt.le)))

def receipt (qs : List (Query (User m))) (X : Mask m q) (pair : User m × Nat) :=
  (issues qs).filter fun z ↦ band qs X z = pair

theorem receipt_size (log : RealLog g qs) (wallet : X.OutsideWallet qs k)
    (h : (x,d) ∈ labels qs (retained q k qs) X) (pos : 0 < d) :
    k+1 ≤ (receipt qs X (x,d)).card := by
  rcases mem_classes.mp (mem_labels.mp h) with ⟨i,mem,rfl⟩ | ⟨_,_,rfl⟩
  · obtain ⟨yes,up⟩ := mem_owned.mp mem
    obtain ⟨u,rot,s,leak,seen,few⟩ := retained_row.mp yes
    obtain rfl := log.unique _ (Nat.succ_pos _) x u up rot
    let before := (owned qs X x).filter (· ≤ i)
    have any : before.Nonempty := Finset.card_pos.mp pos
    let j := before.max' any
    obtain ⟨hit,le⟩ := Finset.mem_filter.mp (before.max'_mem any)
    obtain ⟨mark,sent⟩ := mem_owned.mp hit
    obtain ⟨_,_,_,cut⟩ := log.time.locate leak
    have active := (cut.seen_iff (Nat.succ_pos _) sent).mpr
      ((Nat.succ_le_succ (show j.val ≤ i.val from le)).trans_lt (cut.inside _ seen))
    let later := (Scan.personalEvents qs s x).filter (j.val+1 < ·)
    have enough : k ≤ later.card := (wallet _ _ leak).2 j mark active sent
    have missing : j.val+1 ∉ later := fun h ↦ (Nat.lt_irrefl _ (Finset.mem_filter.mp h).2)
    have total : k+1 ≤ later.card+1 := Nat.succ_le_succ enough
    rw [← Finset.card_insert_of_notMem missing] at total
    refine total.trans (Finset.card_le_card_of_injOn (Prod.mk x) ?_ ?_)
    · intro a ha
      have info : a ∈ Scan.personalEvents qs s x ∧ j.val+1 ≤ a := by
        rcases Finset.mem_insert.mp ha with rfl | after
        · exact ⟨Scan.mem_personalEvents.mpr ⟨active,.inr sent⟩,le_rfl⟩
        obtain ⟨used,lt⟩ := Finset.mem_filter.mp after
        exact ⟨used,lt.le⟩
      apply Finset.mem_filter.mpr
      refine ⟨issue info.1,band_eq log.time wallet leak few (Scan.mem_personalEvents.mp info.1).1 ?_⟩
      intro l inSet weak
      have prior : l ≤ j := before.le_max' l (Finset.mem_filter.mpr ⟨inSet,weak⟩)
      exact (Nat.succ_le_succ (show l.val ≤ j.val from prior)).trans info.2
    · exact fun _ _ _ _ eq ↦ (Prod.mk.inj eq).2
  exact (Nat.lt_irrefl _ pos).elim

theorem positive_total (log : RealLog g qs) (wallet : X.OutsideWallet qs k) :
    ((labels qs (retained q k qs) X).filter (fun z ↦ 0 < z.2)).card * (k+1) ≤
      (issues qs).card := by
  let S := (labels qs (retained q k qs) X).filter (fun z ↦ 0 < z.2)
  calc
    _ = ∑ _ ∈ S, (k+1) := by simp [S]
    _ ≤ ∑ z ∈ S, (receipt qs X z).card :=
      Finset.sum_le_sum fun z m ↦ receipt_size log wallet
        (Finset.mem_filter.mp m).1 (Finset.mem_filter.mp m).2
    _ = ((issues qs).filter (fun a ↦ band qs X a ∈ S)).card :=
      Finset.sum_card_fiberwise_eq_card_filter _ _ _
    _ ≤ _ := Finset.card_filter_le _ _

theorem has_owner (log : Actual g qs)
    (h : (x,d) ∈ labels qs (retained q k qs) X) : x ∈ users qs := by
  have present (v : View) (leak : Query.compromise x v ∈ qs) : x ∈ users qs :=
    List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,Scan.mem_leaks.mpr leak,rfl⟩)
  rcases mem_classes.mp (mem_labels.mp h) with ⟨i,mem,_⟩ | ⟨_,bit,_⟩
  · obtain ⟨yes,up⟩ := mem_owned.mp mem
    obtain ⟨u,rot,s,leak,_⟩ := retained_row.mp yes
    obtain rfl := log.unique _ (Nat.succ_pos _) x u up rot
    exact present s leak
  obtain ⟨v,leak,_⟩ := retained_initial.mp bit
  exact present v leak

theorem zero_total (log : Actual g qs) :
    ((labels qs (retained q k qs) X).filter (fun z ↦ ¬0 < z.2)).card ≤
      (users qs).card := by
  refine Finset.card_le_card_of_injOn Prod.fst ?_ ?_
  · exact fun z hz ↦ has_owner log (Finset.mem_filter.mp hz).1
  intro a ha b hb eq
  exact Prod.ext eq ((Nat.eq_zero_of_not_pos (Finset.mem_filter.mp ha).2).trans
    (Nat.eq_zero_of_not_pos (Finset.mem_filter.mp hb).2).symm)

theorem total (log : RealLog g qs) (wallet : X.OutsideWallet qs k) :
    (labels qs (retained q k qs) X).card ≤ (users qs).card + (issues qs).card / (k+1) := by
  rw [add_comm,← Finset.card_filter_add_card_filter_not (fun z ↦ 0 < z.2)]
  exact Nat.add_le_add ((Nat.le_div_iff_mul_le (Nat.succ_pos k)).mpr (positive_total log wallet))
    (zero_total log.toActual)

theorem minimum_issues (log : RealLog t.dag t.log)
    (clear : Common.clear q use k t = true) :
    minimum q k use t ≤ (users t.log).card + (issues t.log).card / (k+1) :=
  min_le_of_right_le (total log (Scan.outsideWallet_iff.mp clear))

theorem minimum_bound (log : RealLog t.dag t.log)
    (clear : Common.clear q use k t = true) (limit : t.log.length ≤ q+1) :
    minimum q k use t ≤ (users t.log).card + (q+1) / (k+1) :=
  (minimum_issues log clear).trans
    (Nat.add_le_add_left (Nat.div_le_div_right (issues_bound.trans limit)) _)

end Count

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
