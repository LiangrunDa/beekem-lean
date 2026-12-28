module

public import Proofs.BeeKEM.Security.PhaseTrafficClockSketch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

variable {m q k r d e : Nat} {s i j a b u v : Wide.Slot q} {x y z : User m}
    {t w : Trace m} {qs ys : List (Query (User m))}

variable {H : Sketch m}
open Neighborhood (Coord)
open Pack.Labeling (Limits permitted_initial permitted_row)

structure Regular (H : Sketch m) (q : Nat) (t : Trace m) : Prop where
  real : Truth t
  bound : t.log.length ≤ q+1
  alone : Alone q t
  fit : Fits H q t

theorem Regular.transfer_leaf (left : Regular H q t) (right : Regular H q w)
    (same : group q t = group q w)
    (need : (Common.least q (Common.all m) t).initial x = true) :
    (Common.least q (Common.all m) w).initial x = true := by
  obtain ⟨i,hit,old⟩ := Common.least_initial.mp need
  obtain ⟨j,point,h⟩ := Matched.of_group left.real right.real left.bound right.bound
    left.alone right.alone left.fit right.fit hit same
  exact Common.least_initial.mpr ⟨j,point,h.needs old⟩

theorem Regular.transfer_row (left : Regular H q t) (right : Regular H q w)
    (same : group q t = group q w)
    (need : (Common.least q (Common.all m) t).row a = true)
    (up : Query.update x (b.val+1) ∈ w.log)
    (this : (field m q).get a (throughRow a t.log) = (field m q).get b (throughRow b w.log)) :
    (Common.least q (Common.all m) w).row b = true := by
  obtain ⟨i,hit,prior⟩ := Common.least_row.mp need
  obtain ⟨j,point,h⟩ := Matched.of_group left.real right.real left.bound right.bound
    left.alone right.alone left.fit right.fit hit same
  obtain ⟨y,rot⟩ := Bands.Mirror.active_least _ need
  have clk := match_row left.real.ground.serial right.real.ground.serial left.bound right.bound
    rot up this
  obtain ⟨s,dep,fresh,eq⟩ := h.lift prior rot
  obtain rfl := key_eq right.real.ground.serial fresh up (eq.symm.trans clk)
  exact Common.least_row.mpr ⟨j,point,dep⟩

theorem Regular.separated (left : Regular H q t) (right : Regular H q w)
    (same : group q t = group q w) (possible : Filtered.possible q k w = true)
    (c : Coord m q) : clash (field m q) k w t c = false := by
  have ok := Scan.outsideWallet_iff.mp (show Scan.outsideWallet
    (Common.least q (Common.all m) w) w.log k = true from possible)
  simp only [clash,Bool.and_eq_false_imp,Bool.and_eq_true,and_imp,Bool.not_eq_false',beq_iff_eq]
  cases c with
  | inl x =>
    intro need _
    exact permitted_initial.mpr fun z leak ↦ (ok x z leak).1 (left.transfer_leaf right same need)
  | inr i =>
    intro need eq
    simp only [tag,Learning.Joint.limits,Limits.atSite,Pack.Labeling.siteOf,
      Feature.cut,Feature.unpack_key,Option.some.injEq] at eq
    exact permitted_row.mpr fun x z leak seen up ↦
      (ok x z leak).2 i (left.transfer_row right same need up eq) seen up

theorem Regular.compatible (left : Regular H q t) (right : Regular H q w)
    (same : group q t = group q w) (pt : Filtered.possible q k t = true)
    (pw : Filtered.possible q k w = true) :
    edge (field m q) k t w = false := by
  simp only [edge,List.any_eq_false,Pack.Labeling.mem_coords,true_implies,
    Bool.not_eq_true,Bool.or_eq_false_iff]
  exact fun c ↦ ⟨right.separated left same.symm pt c,left.separated right same pw c⟩

theorem buckets {pool : Set (Trace m)}
    (ok : ∀ t ∈ pool, Regular H q t) (possible : ∀ t ∈ pool, Filtered.possible q k t = true) :
    Shard.Buckets (rule m q) k 2 pool := by
  refine Shard.buckets_iff.mpr ⟨fun _ ↦ 0,?_⟩
  intro a b same hit
  have good := (ok a a.2).compatible (ok b b.2) same (possible a a.2) (possible b b.2)
  exact (Bool.false_ne_true (good.symm.trans hit)).elim

theorem partitions {pool : Set (Trace m)} {H : Fin (r+2) → Sketch m}
    (ok : ∀ t ∈ pool, ∃ a, Regular (H a) q t)
    (possible : ∀ t ∈ pool, Filtered.possible q k t = true) :
    Shard.Buckets (rule m q) k (r+2) pool := by
  choose c reg using fun t : pool ↦ ok t t.2
  refine Shard.buckets_iff.mpr ⟨c,?_⟩
  intro a b same hit eq
  have left := reg a
  rw [eq] at left
  have good := left.compatible (reg b) same (possible a a.2) (possible b b.2)
  exact Bool.false_ne_true (good.symm.trans hit)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows
