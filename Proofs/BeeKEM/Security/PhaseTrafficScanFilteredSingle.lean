module

public import Proofs.BeeKEM.Security.PhaseTrafficScanFiltered
public import Proofs.BeeKEM.Security.PhaseLearningPruneFilteredCharges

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

theorem same_retention (log : List.Forall₂ Weakens qs ys) :
    retained q k qs = retained q k ys := by
  simp only [retained,Bands.snapshots,Scan.later,Scan.lastAdd,Scan.personalEvents,Scan.added,
    Scan.issuedAfter,Phase.leaks log,Phase.joins log,Phase.updates log]
  rfl

theorem same_labels (log : List.Forall₂ Weakens qs ys) :
    labels qs X Y = labels ys X Y := by
  have eq (x : User m) : Bands.Mirror.rank qs Y x = Bands.Mirror.rank ys Y x := by
    funext i
    simp only [Bands.Mirror.rank,owned,Phase.updates log]
  simp only [labels,classes,eq,owned,Phase.updates log]
  rfl

theorem same_issues (log : List.Forall₂ Weakens qs ys) : Count.issues qs = Count.issues ys :=
  congrArg List.toFinset (projection log Count.owner (by intros; rfl))

theorem same_least (hit : Captures lo hi 0 k [] t v) (short : hi-lo ≤ 1)
    (point : Phase.target lo hi (Common.all m) t.log i) :
    Common.least q (Common.all m) v = rosterLeast t.dag t.log i := by
  have weak : List.Forall₂ Weakens t.log v.log := by
    rw [hit.2.1]
    exact window_weakens _ _ _
  have lower : Sub (rosterLeast t.dag t.log i) (Common.least q (Common.all m) v) := by
    apply rosterLeast_subset
    · apply (Phase.rostered_iff weak _ _).mpr
      rw [← hit.1]
      exact Common.least_rostered _ _ _
    apply Common.least_target
    rw [hit.2.1]
    exact (Phase.target_iff ..).mp point
  have upper : Sub (Common.least q (Common.all m) v) (rosterLeast t.dag t.log i) := by
    apply Common.least_minimal
    · rw [hit.1]
      exact (Phase.rostered_iff weak _ _).mp (rosterLeast_rostered _ _ _)
    intro j target
    rw [hit.2.1] at target
    rw [((Phase.target_iff ..).mpr target).unique short point]
    exact rosterLeast_active ..
  suffices ∀ {X Y : Mask m q}, Sub X Y → Sub Y X → X = Y from this upper lower
  rintro ⟨x,u⟩ ⟨y,w⟩ a b
  exact congrArg₂ Mask.mk (funext fun z ↦ Bool.eq_iff_iff.mpr ⟨a.1 z,b.1 z⟩)
    (funext fun j ↦ Bool.eq_iff_iff.mpr ⟨a.2 j,b.2 j⟩)

def demand (k : Nat) (t : Transcript (User m)) (i : Wide.Slot q) :=
  let X := rosterLeast t.dag t.log i
  let Y := retained q k t.log
  min (labels t.log X Y).card (labels t.log Y X).card

theorem same_demand (hit : Captures lo hi 0 k [] t v) (short : hi-lo ≤ 1)
    (point : Phase.target lo hi (Common.all m) t.log i) :
    minimum q k (Common.all m) v = demand k t i := by
  have log : List.Forall₂ Weakens t.log v.log := by
    rw [hit.2.1]
    exact window_weakens _ _ _
  unfold minimum Bands.Mirror.count demand
  rw [same_least hit short point,← same_retention log]
  simp only [Bool.false_eq_true,↓reduceIte,← same_labels log]

theorem no_demand (hit : Captures lo hi 0 k [] t v)
    (miss : ¬∃ i : Wide.Slot q, Phase.target lo hi (Common.all m) t.log i) :
    minimum q k (Common.all m) v = 0 := by
  have none : ¬∃ i : Wide.Slot q, Common.Targets (Common.all m) v.log i := by
    rw [hit.2.1]
    exact fun ⟨i,p⟩ ↦ miss ⟨i,(Phase.target_iff ..).mpr p⟩
  have h : Bands.Mirror.count q k (Common.all m) v true = 0 := by
    simp [Bands.Mirror.count,Common.least_of_empty none,labels,classes,owned]
    ext
    simp
  simp [minimum,h]

def Short (r k : Nat) (t : Transcript (User m)) (i : Wide.Slot q) :=
  (rosterLeast t.dag t.log i).OutsideWallet t.log k →
    r < (users t.log).card + (Count.issues t.log).card / (k+1) → demand k t i ≤ r

theorem single (hit : Captures lo hi 0 k [] t v) (short : hi-lo ≤ 1)
    (possible : Filtered.possible q k v = true)
    (ok : ∀ i : Wide.Slot q, Phase.target lo hi (Common.all m) t.log i → Short r k t i) :
    Remaining r q k v := by
  intro need
  by_cases seen : ∃ i : Wide.Slot q, Phase.target lo hi (Common.all m) t.log i
  · obtain ⟨i,here⟩ := seen
    rw [same_demand hit short here]
    apply ok i here
    · obtain ⟨M,valid⟩ := Common.clear_iff.mp possible
      have raw : Phase.cover lo hi (Common.all m) k t M := by
        rw [Phase.cover_iff,Common.ValidMask]
        rw [Common.ValidMask,hit.1,hit.2.1] at valid
        exact valid
      exact rosterLeast_wallet raw.2.1 (raw.1 _ here) raw.2.2
    have log : List.Forall₂ Weakens t.log v.log := by
      rw [hit.2.1]
      exact window_weakens _ _ _
    unfold users at *
    rwa [same_issues log,Phase.leaks log]
  rw [no_demand hit seen]
  exact Nat.zero_le _

end Intervals

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
