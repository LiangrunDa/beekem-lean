module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossWidth
public import Proofs.BeeKEM.Security.PhaseTrafficGuardCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross

open IdealSecret SingleChallenge Wide Wide.Select
open Wide.Select.Timing

open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune.Filtered
open Common.Pack

namespace Projection

variable {m q k d W n L : Nat} {i j : Wide.Slot q} {x : User m}
  {t v : Trace m} {xs : Set (Trace m)} {use : Common.Access m}
  {label : Trace m → Fin L} {B : Nat}

open Phase.Traffic

namespace Script

variable {qs : List (Query (User m))} {e : Nat}

def trimmed (t : Trace m) : Trace m :=
  { t with log := Guard.complete (Journal.key t.log) }

theorem serial (ok : Serial d qs) (pos : 0 < d) : Serial d (Journal.key qs) := by
  induction qs generalizing d with
  | nil => exact trivial
  | cons a as ih =>
    rw [Journal.key,List.filter_cons]
    rcases ok with ⟨off,order⟩ | ⟨on,order⟩
    · split
      · exact .inl ⟨off,ih order pos⟩
      exact ih order pos
    rw [ite_eq_left (Journal.keep_of_pos (pos.trans_eq on.symm))]
    exact .inr ⟨on,ih order (Nat.succ_pos _)⟩

theorem serial_complete (ok : Serial d qs) : Serial d (Guard.complete qs) := by
  unfold Guard.complete
  induction List.finRange (m+1) with
  | nil => exact ok
  | cons a as ih => exact .inl ⟨rfl,ih⟩

theorem through_complete (qs : List (Query (User m))) (i : Wide.Slot q) :
    throughRow i (Guard.complete qs) = Guard.complete (throughRow i qs) := by
  unfold Guard.complete
  induction List.finRange (m+1) with
  | nil => rfl
  | cons a as ih => exact congrArg (Query.create a 0 :: ·) ih

theorem key_complete (qs : List (Query (User m))) :
    Journal.key (Guard.complete qs) = Journal.key qs := by
  unfold Guard.complete
  induction List.finRange (m+1) with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem key_twice (qs : List (Query (User m))) :
    Journal.key (Journal.key qs) = Journal.key qs := by
  simp [Journal.key,List.filter_filter]

theorem front (t : Trace m) (i : Wide.Slot q) :
    throughRow i (trimmed t).log = Guard.complete (Journal.word i t) := by
  rw [trimmed,through_complete,Journal.filtered,Journal.word]

theorem word (t : Trace m) (i : Wide.Slot q) :
    Journal.word i (trimmed t) = Journal.word i t := by
  rw [Journal.word,front,key_complete,Journal.word,key_twice]

theorem sent (up : IsUpdate (trimmed t).log e) : IsUpdate t.log e := by
  obtain ⟨a,mem⟩ := up
  exact ⟨a,(List.mem_filter.mp (Guard.complete_update.mp mem)).1⟩

theorem event (t : Trace m) (pos : 0 < e) :
    Roster.eventAt t.log e = Roster.eventAt (trimmed t).log e := by
  rw [Journal.event _ pos,Roster.eventAt,Roster.eventAt,trimmed,Guard.complete_events]

theorem stamp (ok : Replayed t) (pos : 0 < e) (up : IsUpdate t.log e) :
    Roster.stamp t.dag t.log e = Roster.stamp t.dag (trimmed t).log e := by
  have root : Roster.creator t.dag t.log e = Roster.creator t.dag (trimmed t).log e := by
    have lo : 0 < Roster.first t.dag e := (Finset.mem_insert.mp (Roster.first_mem t.dag e)).elim
      (fun eq ↦ pos.trans_eq eq.symm) (ok.positive _ pos up _)
    rw [Roster.creator,Roster.creator,event t lo]
  exact Phase.Renew.BranchRule.replay_eq root (fun _ _ ↦ rfl)
    (fun j old ↦ event _ (ok.positive _ pos up j old))

theorem source (ok : Replayed t) (pos : 0 < e) (up : IsUpdate t.log e) (b : User m) :
    Roster.source t.dag t.log e b = Roster.source t.dag (trimmed t).log e b := by
  rw [Roster.source,Roster.source,← stamp ok pos up]
  cases tag : Roster.stamp t.dag t.log e b with
  | none => rfl
  | some idx =>
    cases idx with
    | zero => rfl
    | succ j =>
      have old := ok.prior _ pos up _ _ tag
      simp only [Option.map_some,Roster.entry,event t (ok.positive _ pos up j old)]

theorem replayed (ok : Replayed t) : Replayed (trimmed t) := by
  refine ⟨⟨serial_complete (serial ok.serial (by decide)),
    fun _ pos up ↦ ok.positive _ pos (sent up),?_,?_⟩,?_⟩
  · intro l pos up a j tag
    have live := sent up
    exact ok.prior _ pos live a j ((congrFun (stamp ok pos live) a).trans tag)
  · intro l pos up a cold
    have live := sent up
    have h := (ok.cold _ pos live a ((source ok pos live a).trans cold)).2
    refine ⟨Guard.entered ..,?_⟩
    rintro ⟨j,mem,hj,rot,last⟩
    refine h ⟨j,mem,hj,(List.mem_filter.mp (Guard.complete_update.mp rot)).1,?_⟩
    intro i prev u add
    exact last _ prev u (Guard.complete_add.mpr (List.mem_filter.mpr
      ⟨add,Journal.keep_of_pos (ok.positive _ pos live _ prev)⟩))
  intro r s l pos le
  change t.dag.past l = (Journal.decode (Journal.word s (trimmed t))).past l
  rw [word]
  exact ok.decoded s _ pos le

def mask (i : Wide.Slot q) (qs : List (Query (User m))) : Mask m q :=
  let xs := Guard.complete qs
  rosterLeast (Bands.decode xs) (Guard.complete xs) i

theorem mask_word (ok : Replayed t) (i : Wide.Slot q) :
    mask i (Journal.word i t) = rosterLeast t.dag t.log i := by
  have right := replayed ok
  have equal := Guard.least_eq right i
  rw [Guard.part,Guard.graph,front] at equal
  refine equal.symm.trans ?_
  apply Mask.mk.injEq _ _ _ _ |>.mpr
  constructor
  · change (rosterLeast (trimmed t).dag (trimmed t).log i).initial =
      (rosterLeast t.dag t.log i).initial
    funext b
    rw [Bool.eq_iff_iff,rosterLeast_initial,rosterLeast_initial]
    exact ⟨transfer_need right ok (word t i),transfer_need ok right (word t i).symm⟩
  change (rosterLeast (trimmed t).dag (trimmed t).log i).row = (rosterLeast t.dag t.log i).row
  funext j
  rw [Bool.eq_iff_iff,rosterLeast_row,rosterLeast_row]
  exact ⟨fun h ↦ (transfer right ok (word t i) h).1,
    fun h ↦ (transfer ok right (word t i).symm h).1⟩

end Script

end Projection

end Observe.Windows.Cross

end Proofs.BeeKEM.Security.Live.Agreement
