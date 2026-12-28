module

public import Proofs.BeeKEM.Security.PhaseTrafficClockName

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {W : Nat} {F : Feature m q W}

variable {lo hi : Nat} {C : Diagram m W}

theorem Distinct.projected (h : Distinct F t) (stable : Stable F)
    (log : List.Forall₂ Weakens t.log w.log) : Distinct F w := by
  rintro i j ⟨x,up⟩ ⟨y,rot⟩ eq
  exact h i j ⟨x,(update_same log).mpr up⟩ ⟨y,(update_same log).mpr rot⟩
    ((stable.label_eq log).trans (eq.trans (stable.label_eq log).symm))

theorem immediate_iff (same : w.dag = t.dag) (log : List.Forall₂ Weakens t.log w.log)
    (stable : Stable F) (p : Entry m W) : immediate F t i p ↔ immediate F w i p := by
  cases p with
  | inl x =>
    simp only [immediate,← Scan.rosterLeaf_iff,Scan.rosterLeaf,Scan.needsLeaf,
      Scan.entered,Scan.added,Scan.refreshed,same,Phase.source log,Phase.updates log,
      Phase.joins log,Phase.creators log]
    rfl
  | inr n =>
    simp only [immediate,← Scan.rosterRow_iff,Scan.rosterRow,Scan.latest,same,
      Phase.source log,Phase.updates log,stable.label_eq log]
    rfl

theorem Describes.projected (h : Describes F C t i) (same : w.dag = t.dag)
    (log : List.Forall₂ Weakens t.log w.log) (stable : Stable F) : Describes F C w i := by
  intro j path p
  rw [← immediate_iff same log stable,← stable.label_eq log,← stable.label_eq log]
  exact h j (path_same same log path) p

def Certified (F : Feature m q W) (C : Fin (r+2) → Diagram m W)
    (k : Nat) (t : Trace m) : Prop :=
  Game.Accept k true t → ∀ i : Wide.Slot q, Targets (Common.all m) t.log i →
    (rosterLeast t.dag t.log i).OutsideWallet t.log k →
    Distinct F t ∧ ∃ a, Describes F (C a) t i

def Suitable (F : Feature m q W) (C : Fin (r+2) → Diagram m W)
    (t : Trace m) : Prop :=
  (∀ i : Wide.Slot q, ¬ Targets (Common.all m) t.log i) ∨ ∃ a, Normal F (C a) t

theorem Certified.projected {D : Fin (r+2) → Diagram m W}
    (ok : Certified F D k t) (stable : Stable F)
    (hit : Captures lo hi 0 k [] t w) (short : hi-lo ≤ 1)
    (win : Game.Accept k true w) (possible : Filtered.possible q k w = true) :
    Suitable F D w := by
  by_cases seen : ∃ i : Wide.Slot q, Targets (Common.all m) w.log i
  · obtain ⟨i,target⟩ := seen
    have point : Phase.target lo hi (Common.all m) t.log i := by
      rw [Phase.target_iff,window,← hit.2.1]
      exact target
    have log : List.Forall₂ Weakens t.log w.log := by
      rw [hit.2.1]
      exact window_weakens _ _ _
    have wallet : (Common.least q (Common.all m) w).OutsideWallet w.log k :=
      Scan.outsideWallet_iff.mp possible
    rw [ScanRows.Intervals.same_least hit short point] at wallet
    obtain ⟨distinct,a,h⟩ := ok (hit.score.mp win) i point.original
      ((Phase.outsideWallet_iff log _ _).mpr wallet)
    refine .inr ⟨a,alone hit short,distinct.projected stable log,?_⟩
    intro j other
    rw [alone hit short j i other target]
    exact h.projected hit.1 log stable
  exact .inl (fun i target ↦ seen ⟨i,target⟩)

theorem group_zero : group F t = 0 ↔
    ∀ i : Wide.Slot q, ¬ Targets (Common.all m) t.log i := by
  rw [group]
  cases h : Learning.Teach.Meter.Group.target q t with
  | none =>
    exact iff_of_true rfl (fun i hit ↦ (List.find?_eq_none.mp h) i (List.mem_finRange _)
      ((Common.target_iff ..).mpr hit))
  | some j =>
    exact iff_of_false (Fin.succ_ne_zero _) fun miss ↦
      miss j (Learning.Teach.Meter.Group.found h)

theorem no_hit (no : group F t = 0) (w : Trace m) (a : Neighborhood.Coord m q) :
    clash F k w t a = false := by
  have empty : ¬ ∃ i : Wide.Slot q, Targets (Common.all m) t.log i := by
    rintro ⟨i,hit⟩
    exact group_zero.mp no i hit
  cases a <;>
    simp [clash,Learning.Joint.limits,Pack.Labeling.Limits.low,Common.least_of_empty empty,
      Neighborhood.value]

theorem Suitable.buckets {pool : Set (Trace m)} {D : Fin (r+2) → Diagram m W}
    (ok : ∀ t ∈ pool, Suitable F D t)
    (possible : ∀ t ∈ pool, Filtered.possible q k t = true) :
    Shard.Buckets (rule F) k (r+2) pool := by
  have tag (v : pool) : ∃ a, group F v ≠ 0 → Normal F (D a) v := by
    rcases ok v v.2 with none | ⟨a,h⟩
    · exact ⟨0,fun bad ↦ (bad (group_zero.mpr none)).elim⟩
    exact ⟨a,fun _ ↦ h⟩
  choose c reg using tag
  refine Shard.buckets_iff.mpr ⟨c,?_⟩
  intro a b same hit eq
  change group F a = group F b at same
  have free : edge F k a b = false := by
    by_cases zero : group F b = 0
    · simp only [edge,List.any_eq_false,Pack.Labeling.mem_coords,true_implies,
        Bool.not_eq_true,Bool.or_eq_false_iff]
      exact fun d ↦ ⟨no_hit zero _ d,no_hit (same.trans zero) _ d⟩
    have left := reg a (same ▸ zero)
    rw [eq] at left
    exact left.compatible (reg b zero) same (possible a a.2) (possible b b.2)
  exact Bool.false_ne_true (free.symm.trans hit)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
