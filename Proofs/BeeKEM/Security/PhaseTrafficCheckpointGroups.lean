module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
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

variable {l : View}

open Learning.Teach.Meter.Group (index targetRow)
open Pack.Labeling (Limits permitted_initial permitted_row)
open Neighborhood (Coord)
variable {C : Template m q W} {H : Fin (r+2) → Template m q W} {lo hi : Nat}

theorem Template.same (stable : Stable F) (log : List.Forall₂ Weakens t.log w.log) :
    C.mask F t i = C.mask F w i := by
  unfold Template.mask
  congr 1
  funext a
  apply Bool.eq_iff_iff.mpr
  change (C.mask F t i).row a = true ↔ (C.mask F w i).row a = true
  rw [row_iff,row_iff,Hinted,Hinted,stable.label_eq log]

theorem Fits.projected (ok : Fits F C k t i) (stable : Stable F)
    (eq : w.dag = t.dag) (log : List.Forall₂ Weakens t.log w.log) :
    Fits F C k w i := by
  constructor
  · constructor
    · rintro x ⟨j,dep,leaf⟩
      exact ok.contains.1 x ⟨j,path_same eq log dep,
        (Names.immediate_iff (i := j) eq log stable (.inl x)).mpr leaf⟩
    intro j path ne
    rw [← stable.label_eq log]
    exact ok.contains.2 j (path_same eq log path) ne
  rw [← Template.same stable log]
  exact (Phase.outsideWallet_iff log _ _).mp ok.wallet

def Regular (F : Feature m q W) (H : Fin (r+2) → Template m q W)
    (k : Nat) (t : Trace m) : Prop :=
  Alone q t ∧ ∃ a, ∀ i, Targets (Common.all m) t.log i → Fits F (H a) k t i

theorem Suitable.projected (ok : Suitable F H k t) (stable : Stable F)
    (hit : Captures lo hi 0 k [] t w) (short : hi-lo ≤ 1) :
    Regular F H k w := by
  have one := alone (q := q) hit short
  refine ⟨one,?_⟩
  by_cases seen : ∃ i : Wide.Slot q, Targets (Common.all m) w.log i
  · obtain ⟨i,target⟩ := seen
    have point : Phase.target lo hi (Common.all m) t.log i := by
      rw [Phase.target_iff,window,← hit.2.1]
      exact target
    obtain ⟨a,fit⟩ := ok _ point.original
    have log : List.Forall₂ Weakens t.log w.log := by
      rw [hit.2.1]
      exact window_weakens _ _ _
    exact ⟨a,fun j other ↦ (one i j target other) ▸ fit.projected stable hit.1 log⟩
  exact ⟨0,fun j other ↦ (seen ⟨j,other⟩).elim⟩

def rule (F : Feature m q W) : Shard.Rule m q (q+2) W :=
  ⟨Nat.succ_pos _,F,(targetRow m q).group⟩

theorem same_target (quiet : Alone q t) (hit : Targets (Common.all m) t.log i)
    (eq : (targetRow m q).group t = (targetRow m q).group w) :
    Targets (Common.all m) w.log i := by
  change index (Learning.Teach.Meter.Group.target q t) =
    index (Learning.Teach.Meter.Group.target q w) at eq
  rw [located hit quiet] at eq
  cases found : Learning.Teach.Meter.Group.target q w with
  | none =>
    rw [found] at eq
    exact (Fin.succ_ne_zero _ eq).elim
  | some j =>
    rw [found] at eq
    obtain rfl := Fin.succ_injective _ eq
    exact Learning.Teach.Meter.Group.found found

theorem Fits.separate (left : ∀ i, Targets (Common.all m) t.log i → Fits F C k t i)
    (right : ∀ i, Targets (Common.all m) w.log i → Fits F C k w i)
    (quiet : Alone q t) (same : (targetRow m q).group t = (targetRow m q).group w)
    (c : Coord m q) : clash F k w t c = false := by
  simp only [clash,Bool.and_eq_false_imp,Bool.and_eq_true,and_imp,Bool.not_eq_false',beq_iff_eq]
  cases c with
  | inl x =>
    intro need _
    obtain ⟨i,hit,h⟩ := Common.least_initial.mp need
    have valid := right i (same_target quiet hit same)
    exact permitted_initial.mpr fun z leak ↦
      (valid.wallet x z leak).1 (first_iff.mpr ((left _ hit).contains.1 _ h))
  | inr a =>
    intro need eq
    obtain ⟨i,hit,path⟩ := Common.least_row.mp need
    have valid := right i (same_target quiet hit same)
    simp only [tag,Learning.Joint.limits,Limits.atSite,Pack.Labeling.siteOf,
      Feature.cut,Feature.unpack_key,Option.some.injEq] at eq
    have used := (left _ hit).contains.row path
    have agree : label F t a = label F w a := eq
    rw [row_iff,Hinted,agree] at used
    exact permitted_row.mpr fun x z leak seen up ↦
      (valid.wallet x z leak).2 a (row_iff.mpr used) seen up

theorem buckets {pool : Set (Trace m)}
    (ok : ∀ t ∈ pool, Regular F H k t) :
    Shard.Buckets (rule F) k (r+2) pool := by
  choose paint goodAt using fun t : pool ↦ (ok t t.2).2
  refine Shard.buckets_iff.mpr ⟨paint,?_⟩
  intro a b same hit eq
  have left := goodAt a
  rw [eq] at left
  have none : edge F k a b = false := by
    simp only [edge,List.any_eq_false,Pack.Labeling.mem_coords,true_implies,
      Bool.not_eq_true,Bool.or_eq_false_iff]
    exact fun j ↦ ⟨Fits.separate (goodAt b) left (ok b b.2).1 same.symm j,
      Fits.separate left (goodAt b) (ok a a.2).1 same j⟩
  exact Bool.false_ne_true (none.symm.trans hit)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
