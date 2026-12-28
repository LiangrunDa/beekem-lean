module

public import Proofs.BeeKEM.Security.PhaseLearningPruneShardFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open HeldOut (Trace)

structure Menu (m q L W H : Nat) where
  pos : 0 < L
  fallback : Fin H
  field : Feature m q W
  group : Fin H → Trace m → Fin L

namespace Menu

variable {m q L W H B n r u k t : Nat} {pool : Set (Trace m)}

def rule (M : Menu m q L W H) (i : Fin H) : Rule m q L W :=
  ⟨M.pos,M.field,M.group i⟩

def passes (F : Feature m q W) (k : Nat) (Y : Fin n → Trace m) (c : Fin n → Fin B) : Bool :=
  (List.finRange n).all fun a ↦ (List.finRange n).all fun b ↦
    !edge F k (Y a) (Y b) || decide (c a ≠ c b)

theorem passes_iff (F : Feature m q W) (k : Nat) (Y : Fin n → Trace m) (c : Fin n → Fin B) :
    passes F k Y c = true ↔ (F.data Y c (Common.all m)).WalletPairs k := by
  rw [wallet_iff]
  simp only [passes,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,
    Bool.not_eq_true',decide_eq_true_eq]
  refine forall_congr' fun a ↦ forall_congr' fun b ↦ ?_
  cases edge F k (Y a) (Y b) <;> simp

def pick (fallback : Fin H) (test : Fin H → Bool) : Fin H :=
  ((List.finRange H).find? test).getD fallback

theorem pick_good {test : Fin H → Bool} (fallback : Fin H) (ok : ∃ i, test i = true) :
    test (pick fallback test) = true := by
  unfold pick
  cases h : (List.finRange H).find? test with
  | none =>
    obtain ⟨i,hits⟩ := ok
    exact (List.find?_eq_none.mp h i (List.mem_finRange i) hits).elim
  | some _ => exact List.find?_some h

variable (M : Menu m q L W H)

def label (r u : Nat) (pos : 0 < u) (k n : Nat) (Y : Fin n → Trace m) :
    Fin n → Fin (L * Many.Exact.width r u) :=
  let f := fun i ↦ Shard.label (M.rule i) r u pos k n Y
  f (pick M.fallback fun i ↦ passes M.field k Y (f i))

def plan (r u : Nat) (pos : 0 < u) : Plan m q (L * Many.Exact.width r u) W :=
  ⟨Nat.mul_pos M.pos (Many.Exact.width_pos r pos),M.field,M.label r u pos⟩

theorem passes_selected (pos : 0 < u) (Y : Fin n → Trace m) :
    passes M.field k Y (M.label r u pos k n Y) = true ↔
      ∃ i, passes M.field k Y (Shard.label (M.rule i) r u pos k n Y) = true :=
  ⟨fun ok ↦ ⟨_,ok⟩,fun ok ↦ pick_good _ ok⟩

theorem ready_of_sample (pos : 0 < u) (good : Set (Joint.Pair m))
    (ok : ∀ Y : Fin t → Joint.Pair m, (∀ i, Y i ∈ good) →
      ∃ j, (BatchFit.data (Shard.plan (M.rule j) r u pos) k Y).WalletPairs k) :
    Prune.Ready (M.plan r u pos) k t good := by
  intro Y inside
  apply (passes_iff M.field k (Joint.combine k Y) _).mp
  apply (M.passes_selected pos _).mpr
  obtain ⟨j,pass⟩ := ok Y inside
  exact ⟨j,(passes_iff ..).mpr pass⟩

theorem ready (pos : 0 < u) (bound : t*2 ≤ u^(r+1))
    (ok : ∃ i, Buckets (M.rule i) k (r+2) pool) :
    Prune.Ready (M.plan r u pos) k t {v | Joint.Eligible k pool v} := by
  obtain ⟨i,hi⟩ := ok
  exact M.ready_of_sample pos _ fun Y member ↦ ⟨i,hi.ready pos bound Y member⟩

end Menu

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard
