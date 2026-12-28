module

public import Proofs.BeeKEM.Security.PhaseLearningPruneEdge
public import Proofs.BeeKEM.Security.PhaseTrafficGuard

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

variable {F : Feature m q W} {pool : Set (Trace m)} {r : Nat}
    {D : Online m q B} {i : Fin B} {x : Trace m} {α : Type}
    {v : α → Trace m} {c : α → Fin B}

open Pack.Labeling (HasLeaf HasRow)

theorem Between.valid (ok : Between F k D i x) (actual : Replayed x) :
    ValidMask (Common.all m) k x (Traffic.Guard.guarded D F i x) :=
  Traffic.Guard.valid D F i x actual ok.initial ok.row ok.wallet

theorem exists_iff :
    (∃ D : Online m q B, ∀ a, Between F k D (c a) (v a)) ↔
    (F.data v c (Common.all m)).WalletPairs k := by
  classical
  refine ⟨fun ⟨_,ok⟩ ↦ pairs_of_between ok,?_⟩
  intro ok
  let S := F.data v c (Common.all m)
  let T : Online m q B :=
    ⟨fun i x ↦ decide (S.HasLeaf i x),fun i j xs ↦ decide (S.HasRow i j xs)⟩
  refine ⟨T,?_⟩
  intro a
  refine ⟨fun u h ↦ decide_eq_true (show S.HasLeaf (c a) u from ⟨a,rfl,h⟩),
    fun j h ↦ decide_eq_true (show S.HasRow (c a) j (S.view a j) from ⟨a,rfl,rfl,h⟩),?_⟩
  intro x z leak
  constructor
  · intro select
    obtain ⟨b,eq,on⟩ : S.HasLeaf (c a) x := of_decide_eq_true select
    exact (ok a b eq x z leak).1 on
  intro j select
  obtain ⟨b,eq,same,on⟩ : S.HasRow (c a) j (S.view a j) := of_decide_eq_true select
  exact (ok a b eq x z leak).2 j on same

theorem feasible_iff :
    Feasible F k B pool ↔ ∃ d : pool → Fin B,
      ∀ a b : pool, edge F k a b = true → d a ≠ d b := by
  constructor
  · intro ok
    obtain ⟨d,good⟩ := ok.pairs (v := fun a : pool ↦ a.1) fun a ↦ a.2
    exact ⟨d,wallet_iff.mp good⟩
  rintro ⟨d,h⟩
  obtain ⟨D,good⟩ := exists_iff.mpr
    ((wallet_iff (c := d) (v := fun a : pool ↦ a.1) (F := F) (k := k)).mpr h)
  exact ⟨D,fun x hx ↦ ⟨d ⟨x,hx⟩,good ⟨x,hx⟩⟩⟩

theorem individual (ok : Feasible F k B pool) (hx : x ∈ pool) : Possible q k x := by
  obtain ⟨D,cover⟩ := ok
  obtain ⟨i,sub⟩ := cover _ hx
  exact ⟨Common.least q (Common.all m) x,fun _ ↦ Common.least_target,
    Common.least_rostered q _ _, sub.wallet.down sub.initial sub.row⟩

theorem guarded_union {Y : Fin n → Trace m} {d : Fin n → Fin B}
    (ok : (F.data Y d (Common.all m)).WalletPairs k) (a : Fin n)
    (actual : Replayed (Y a)) :
    ValidMask (Common.all m) k (Y a) (Traffic.Guard.guarded
      (F.data Y d (Common.all m)).unionTable F (d a) (Y a)) :=
  (union_between ok a).valid actual

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune
