module

public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorRoster
public import Proofs.BeeKEM.Security.CommonPackFeatureClip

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

namespace Example

open Live.Growing Live.Growing.RepeatedRecovery
open Broadcast.CommonRound
open IdealSecret
variable {P : Suite} {p n : Nat} {xs : List (User m)} {w : Watch}
    {u : User m} {z : Public.Group (User m) P} {y : Query (User m)}

local notation "team" => a :: b :: xs
local notation "startOp" => Growing.RepeatedRecovery.target p xs.length

theorem latest (seen : e ∈ s) (up : Query.update x e ∈ qs)
    (before : ∀ u d, Query.add u x d ∈ qs → d < e) :
    ∃ d, e ≤ d ∧ d ∈ s ∧ Query.update x d ∈ qs ∧ Scan.issuedAfter qs s x d = 0 := by
  let L := Scan.personalEvents qs s x
  have mem : e ∈ L := Scan.mem_personalEvents.mpr ⟨seen,.inr up⟩
  have h : L.Nonempty := ⟨_,mem⟩
  let d := L.max' h
  have le : e ≤ d := L.le_max' _ mem
  have endAt : d ∈ L := L.max'_mem h
  obtain ⟨present,fresh⟩ := Scan.mem_personalEvents.mp endAt
  refine ⟨d,le,present,fresh.resolve_left ?_,?_⟩
  · rintro ⟨u,hit⟩
    exact le.not_gt (before u _ hit)
  rw [Scan.issuedAfter,Finset.card_eq_zero]
  apply Finset.eq_empty_of_forall_notMem
  intro i hit
  obtain ⟨event,higher⟩ := Finset.mem_filter.mp hit
  exact higher.not_ge (L.le_max' i event)

variable (reached : Broadcast.Reached P a b xs p r w t.dag t.log)
    (room : edge p xs.length ≤ q+1)

include reached room

theorem after (pos : 0 < k) (serial : Serial 1 t.log) (len : t.log.length ≤ q+1)
    {e : Nat} (hit : (x,e) ∈ (team).zipIdx startOp) :
    ∃ j ∈ owned t.log (retained q k t.log) x, e ≤ j.val+1 := by
  obtain ⟨s,leak,all⟩ := reached.compromised (x := x) (by
    have h : x ∈ ((team).zipIdx startOp).map Prod.fst :=
      List.mem_map.mpr ⟨_,hit,rfl⟩
    simpa using h)
  obtain ⟨i,num,_,_⟩ := target_marked reached room hit
  have early (u : User m) (d : Nat) (inv : Query.add u x d ∈ t.log) : d < e := by
    obtain ⟨z,eq,_⟩ := reached.shape
    rw [eq] at inv
    exact (Broadcast.entries reached.unique inv).2.trans_le (List.mem_zipIdx hit).1
  obtain ⟨d,le,seen,rot,none⟩ := latest (all _ _ hit) (reached.event hit).2 early
  have op := Feature.Recovery.serial_bound serial rot
  change d < 1 + t.log.length at op
  let j := Repeated.slot q d
  have eq : j.val+1 = d := by
    rw [show j = Repeated.slot q d from rfl,Repeated.slot_val (show d ≤ q+1 by omega)]
    omega
  refine ⟨j,mem_owned.mpr ?_,le.trans_eq eq.symm⟩
  rw [eq]
  exact ⟨retained_row.mpr ⟨x,by rwa [eq],s,leak,by rwa [eq],by rwa [eq,none]⟩,rot⟩

theorem before (pos : 0 < k) :
    ∃ j ∈ owned t.log (retained q k t.log) a, j.val+1 < startOp := by
  obtain ⟨sent,ex,_⟩ := reached.early (p+1) (Nat.succ_pos _) le_rfl (by simp [Growing.RepeatedRecovery.observe])
  have bound : p+1 ≤ q+1 := by
    unfold edge Growing.RepeatedRecovery.target at room
    omega
  let j := Repeated.slot q (p+1)
  have eq : j.val+1 = p+1 := by
    rw [show j = Repeated.slot q (p+1) from rfl,Repeated.slot_val bound]
    rfl
  have newest : Scan.issuedAfter t.log (earlyView (p+1)) a (p+1) = 0 := by
    rw [Scan.issuedAfter,Finset.card_eq_zero]
    apply Finset.eq_empty_of_forall_notMem
    intro n h
    obtain ⟨mem,lt⟩ := Finset.mem_filter.mp h
    exact lt.not_ge (Nat.le_of_lt_succ (Finset.mem_Ico.mp (Scan.mem_personalEvents.mp mem).1).2)
  refine ⟨j,mem_owned.mpr ⟨retained_row.mpr ⟨a,by rwa [eq],_,ex,?_,?_⟩,by rwa [eq]⟩,?_⟩
  · rw [eq,earlyView]
    exact Finset.mem_Ico.mpr ⟨Nat.succ_pos _,Nat.lt_succ_self _⟩
  · rwa [eq,newest]
  · rw [eq]
    unfold Growing.RepeatedRecovery.target
    omega

theorem back (pos : 0 < k) (serial : Serial 1 t.log) (len : t.log.length ≤ q+1) :
    (team).length < count q k (Common.all m) t false := by
  let X := Common.least q (Common.all m) t
  let Y := retained q k t.log
  have all : (team).toFinset ⊆ people t.log Y := by
    intro v member
    obtain ⟨e,hit⟩ := Broadcast.event (List.mem_toFinset.mp member) startOp
    obtain ⟨j,mem,_⟩ := after reached room pos serial len hit
    exact mem_people.mpr (.inr ⟨_,mem⟩)
  let R := labels t.log Y X
  have notOne : ¬ Set.InjOn Prod.fst (↑R : Set (User m × Nat)) := by
    have hit : (a,startOp) ∈ (team).zipIdx startOp := by simp
    obtain ⟨i,eq,target,up⟩ := target_marked reached room hit
    have necessary : i ∈ owned t.log X a :=
      mem_owned.mpr ⟨Common.least_target target,up⟩
    obtain ⟨u,hu,lo⟩ := before reached room pos
    obtain ⟨v,hv,hi⟩ := after reached room pos serial len hit
    have lt : u < i := Nat.lt_of_succ_lt_succ (lo.trans_eq eq.symm)
    have ge : i ≤ v := Nat.le_of_succ_le_succ (eq.le.trans hi)
    intro inj
    have same := inj (row_label (Y := X) hu) (row_label (Y := X) hv) rfl
    exact (rank_lt necessary lt ge).ne (congrArg Prod.snd same)
  have more : (R.image Prod.fst).card < R.card :=
    lt_of_le_of_ne Finset.card_image_le (mt Finset.card_image_iff.mp notOne)
  rw [show R = labels t.log Y X from rfl,owners] at more
  have small := Finset.card_le_card all
  rw [List.toFinset_card_of_nodup reached.unique] at small
  exact small.trans_lt more

end Example

end Mirror

end Bands
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
