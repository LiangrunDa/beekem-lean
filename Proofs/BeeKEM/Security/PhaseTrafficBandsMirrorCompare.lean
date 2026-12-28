module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorMinimum

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Bands

open Wide.Select.Common.Pack

variable {r h : Nat}

namespace Mirror

open Neighborhood (Sub)
open Common (ValidMask)
open Learning (Replayed)

variable {X Y Z : Mask m q} {c : Book m q r} {l : Fin r}

variable {use : Common.Access m}

theorem negative_le (actual : Serial 1 t.log) (clear : Common.clear q use k t = true)
    (enough : Enough r k t.log (Common.least q use t)) :
    count q k use t false ≤ r := by
  obtain ⟨z,ok⟩ := enough
  have wallet := ok.wallet actual
  have inside := ok.contains actual (Scan.outsideWallet_iff.mp clear)
  exact labels_bound (c := compress q k t.log z) actual
    ⟨sub_flip.mp (wallet_iff.mp wallet),inside⟩

theorem min_of_enough (actual : Serial 1 t.log) (clear : Common.clear q use k t = true)
    (enough : Enough r k t.log (Common.least q use t)) :
    minimum q k use t ≤ r := min_le_of_right_le (negative_le actual clear enough)

def people (qs : List (Query (User m))) (X : Mask m q) : Finset (User m) :=
  Finset.univ.filter fun x ↦ X.initial x = true ∨ (owned qs X x).Nonempty

theorem mem_people : x ∈ people qs X ↔ X.initial x = true ∨ (owned qs X x).Nonempty := by
  simp [people]

theorem owners : (labels qs X Y).image Prod.fst = people qs X := by
  ext u
  simp only [Finset.mem_image,mem_people]
  constructor
  · rintro ⟨⟨v,n⟩,hit,eq⟩
    change v = u at eq
    subst v
    rcases mem_classes.mp (mem_labels.mp hit) with ⟨i,hi,_⟩ | ⟨_,init,_⟩
    · exact .inr ⟨_,hi⟩
    · exact .inl init
  · rintro (mark|⟨i,hit⟩)
    · obtain ⟨d,h⟩ := leaf_label (qs := qs) (Y := Y) mark
      exact ⟨(u,d),h,rfl⟩
    · exact ⟨_,row_label hit,rfl⟩

theorem people_le : (people qs X).card ≤ (labels qs X Y).card :=
  (congrArg Finset.card (owners (Y := Y)).symm).le.trans Finset.card_image_le

def Together (qs : List (Query (User m))) (X : Mask m q) : Prop :=
  ∀ x v, Query.compromise x v ∈ qs → ∀ i ∈ owned qs X x, ∀ j ∈ owned qs X x,
    i.val+1 ∈ v → j.val+1 ∈ v

theorem Together.eq_rank (h : Together qs X) (serial : Serial 1 qs) (log : EntryLog g qs)
    (wallet : X.OutsideWallet qs k) (a : i ∈ owned qs X x) (b : j ∈ owned qs X x) (le : i ≤ j) :
    rank qs (retained q k qs) x i = rank qs (retained q k qs) x j := by
  apply rank_eq le
  intro u hit lo hi
  obtain ⟨active,up⟩ := mem_owned.mp hit
  obtain ⟨v,same,s,leak,seen,small⟩ := retained_row.mp active
  have eq := author_unique serial _ _ up same
  subst v
  have before : i.val+1 ∈ s := by
    by_contra miss
    have lt := log.later leak (Nat.succ_pos _) (mem_owned.mp a).2 miss _ seen up
    exact (Nat.succ_le_succ lo.le).not_gt lt
  have covered := h x s leak _ a _ b before
  have enough := (wallet x s leak).2 j (mem_owned.mp b).1 covered (mem_owned.mp b).2
  exact small.not_ge (enough.trans (Scan.issuedAfter_antitone (Nat.succ_le_succ hi)))

theorem Together.exact_count (h : Together qs X) (serial : Serial 1 qs) (log : EntryLog g qs)
    (wallet : X.OutsideWallet qs k) :
    (labels qs X (retained q k qs)).card = (people qs X).card := by
  rw [← owners (Y := retained q k qs),eq_comm,Finset.card_image_iff]
  rintro ⟨x,d⟩ hd ⟨y,e⟩ he eq
  change x = y at eq
  subst y
  rcases mem_classes.mp (mem_labels.mp hd) with ⟨i,hi,di⟩|⟨nil,_,zero⟩ <;>
    rcases mem_classes.mp (mem_labels.mp he) with ⟨j,hj,ej⟩|⟨nil',_,zero'⟩
  · have same := (le_total i j).elim (h.eq_rank serial log wallet hi hj)
      (fun le ↦ (h.eq_rank serial log wallet hj hi le).symm)
    exact Prod.ext rfl (di.symm.trans (same.trans ej))
  · exact False.elim ((Finset.ne_empty_of_mem hi) nil')
  · exact False.elim ((Finset.ne_empty_of_mem hj) nil)
  · exact Prod.ext rfl (zero.trans zero'.symm)

theorem min_of_people (actual : Serial 1 t.log) (log : EntryLog t.dag t.log)
    (clear : Common.clear q use k t = true) (whole : Together t.log (Common.least q use t))
    (small : (people t.log (Common.least q use t)).card ≤ r) : minimum q k use t ≤ r :=
  min_le_of_left_le ((whole.exact_count actual log (Scan.outsideWallet_iff.mp clear)).le.trans small)

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
