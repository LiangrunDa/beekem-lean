module

public import Proofs.BeeKEM.Security.PhaseCostPruneShardUnaryMain
public import Proofs.BeeKEM.Security.PhaseTrafficBandsMirrorBits
public import Proofs.BeeKEM.Security.CommonPackFeatureRenewCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Timing
open Pack (Feature Online Serial throughRow)
open Learning.BatchFit.Prune (Between)

variable {m q k e : Nat} {x : User m} {s : View} {i : Wide.Slot q}
    {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {X : Mask m q} {use : Common.Access m}

def limit (qs : List (Query (User m))) (x : User m) :=
  (Bands.snapshots qs x).sup fun s ↦ s.sup id + 1

theorem limit_le : limit qs x ≤ e ↔
    ∀ v, Query.compromise x v ∈ qs → v.sup id < e := by
  simp only [limit,Finset.sup_le_iff,Bands.mem_snapshots,Nat.succ_le_iff]

theorem limit_zero : limit qs x = 0 ↔ ∀ v, Query.compromise x v ∉ qs := by
  rw [← Nat.le_zero,limit_le]
  simp

theorem limit_row (log : Timeline g qs) (pos : 0 < e) (up : Query.update x e ∈ qs) :
    limit qs x ≤ e ↔ ∀ v, Query.compromise x v ∈ qs → e ∉ v := by
  rw [limit_le]
  constructor
  · exact fun ok v leak mem ↦ (ok v leak).not_ge (Finset.le_sup (f := id) mem)
  intro ok v leak
  obtain ⟨_,_,r,cut⟩ := log.locate leak
  have le : r ≤ e := le_of_not_gt fun h ↦ ok _ leak ((cut.seen_iff pos up).mpr h)
  have bound : v.sup id ≤ e-1 := Finset.sup_le fun d mem ↦ by
    have := cut.inside d mem
    change d ≤ e-1
    omega
  omega

abbrev Profile (m q : Nat) := User m → Fin (q+3)

def snapshot (q : Nat) (qs : List (Query (User m))) : Profile m q :=
  fun x ↦ ⟨min (limit qs x) (q+2),by omega⟩

theorem snapshot_zero :
    (snapshot q qs x).val = 0 ↔ ∀ v, Query.compromise x v ∉ qs := by
  rw [← limit_zero]
  simp [snapshot]

theorem snapshot_row (log : Timeline g qs) (up : Query.update x (i.val+1) ∈ qs) :
    (snapshot q qs x).val ≤ i.val+1 ↔ ∀ v, Query.compromise x v ∈ qs → i.val+1 ∉ v := by
  rw [← limit_row log (Nat.succ_pos _) up]
  simp only [snapshot]
  have := i.isLt
  omega

def mark (p : Profile m q) : Online m q 2 :=
  Feature.encode (m+2) (fun _ x ↦ decide ((p x).val = 0))
    (fun _ i ↦ Fin.cases false fun x ↦ decide ((p x).val ≤ i.val+1))

def selected (q : Nat) (t : Transcript (User m)) : Mask m q :=
  ((mark (snapshot q t.log)).planWith (Feature.author m q).cut).selected 0 t

theorem initial :
    (selected q t).initial x = true ↔ ∀ s, Query.compromise x s ∉ t.log := by
  change decide ((snapshot q t.log x).val = 0) = true ↔ _
  rw [decide_eq_true_eq,snapshot_zero]

theorem row (time : Timeline t.dag t.log) (seq : Serial 1 t.log)
    (up : Query.update x (i.val+1) ∈ t.log) :
    (selected q t).row i = true ↔ ∀ s, Query.compromise x s ∈ t.log → i.val+1 ∉ s := by
  simp only [selected,Pack.RowPlan.selected,Online.planWith,mark,Feature.cut,Feature.encode_row,
    Feature.author_update x seq up,Fin.cases_succ,decide_eq_true_eq]
  exact snapshot_row time up

theorem outside (time : Timeline t.dag t.log) (seq : Serial 1 t.log) :
    (selected q t).OutsideWallet t.log k := by
  intro u v leak
  exact ⟨fun flag ↦ (initial.mp flag v leak).elim, fun _ flag seen up ↦
    ((row time seq up).mp flag v leak seen).elim⟩

def Keeps (k : Nat) (qs : List (Query (User m))) : Prop :=
  ∀ u v, Query.compromise u v ∈ qs → ∀ j, Scan.issuedAfter qs v u j < k

theorem by_length (big : qs.length < k) : Keeps k qs :=
  fun _ _ _ _ ↦ Scan.issuedAfter_bound.trans_lt big

theorem by_budget (bound : qs.length ≤ q+1) (big : q+2 ≤ k) : Keeps k qs :=
  by_length (lt_of_le_of_lt bound big)

theorem by_absence (none : ∀ u v, Query.compromise u v ∉ qs) : Keeps k qs :=
  fun u v leak ↦ (none u v leak).elim

theorem below (time : Timeline t.dag t.log) (seq : Serial 1 t.log)
    (big : Keeps k t.log) (active : Bands.Mirror.Active X t.log)
    (wallet : X.OutsideWallet t.log k) :
    Neighborhood.Sub X (selected q t) := by
  constructor
  · intro u mark
    apply initial.mpr
    exact fun v leak ↦ (big u v leak _).not_ge (((wallet u v leak).1 mark).trans Scan.later_le)
  · intro s mark
    obtain ⟨u,up⟩ := active s mark
    apply (row time seq up).mpr
    exact fun v leak seen ↦ (big u v leak _).not_ge ((wallet u v leak).2 _ mark seen up)

theorem clear_iff (time : Timeline t.dag t.log) (seq : Serial 1 t.log)
    (big : Keeps k t.log) :
    Common.clear q use k t = true ↔
      Neighborhood.Sub (Common.least q use t) (selected q t) := by
  rw [Common.clear,Scan.outsideWallet_iff]
  exact ⟨below time seq big Bands.Mirror.active_least,
    fun h ↦ (outside time seq).down h.1 h.2⟩

theorem between (time : Timeline t.dag t.log) (seq : Serial 1 t.log)
    (big : Keeps k t.log) (ok : Common.clear q (Common.all m) k t = true) :
    Between (Feature.author m q) k (mark (snapshot q t.log)) 0 t :=
  let small := (clear_iff time seq big).mp ok
  ⟨small.1,small.2,outside time seq⟩

theorem complete (time : Timeline t.dag t.log) (actual : Learning.Replayed t)
    (big : Keeps k t.log) :
    ValidMask use k t (Guard.guarded (mark (snapshot q t.log)) (Feature.author m q) 0 t) ↔
      ∃ Y : Mask m q, ValidMask use k t Y := by
  refine ⟨fun ok ↦ ⟨_,ok⟩,fun someTable ↦ ?_⟩
  obtain ⟨a,b⟩ := (clear_iff time actual.serial big).mp (Common.clear_iff.mpr someTable)
  exact Guard.valid_for _ _ _ _ actual a b (outside time actual.serial)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.LongWindow
