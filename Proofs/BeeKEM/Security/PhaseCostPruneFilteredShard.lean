module

public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredTasks
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredAdequate
public import Proofs.BeeKEM.Security.PhaseCostPruneShardUnary

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Classes

open Wide Wide.Select Wide.Select.Common
open HeldOut (Trace)
open Pack (Feature)
open MeasureTheory IdealSecret SingleChallenge
open Batch.Path (Sources)
open Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount magnitude)
open Oracle.RandomBits (SameTraining)

theorem enough (m q L W : Nat → Nat) (r d z : Nat) (pos : 0 < L z) (hr : 0 < r) :
    trials m q (fun i ↦ Shard.groups m q L W r d i+1) W d z * 2 ≤
      (Shard.limit m q L W r d z)^(r+1) := by
  let u := Shard.limit m q L W r d z
  let b := m z+1+(q z+1)*W z
  let c := Teach.capacity (m z) (q z) (L z*(r+2)) (W z)
  let a := scale d z
  have large : b + 1 ≤ u := by
    have h : b ≤ c := Nat.le_mul_of_pos_left _ (Nat.mul_pos pos (by omega))
    exact le_trans (show b + 1 ≤ c + (z+1) by omega)
      (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) (scale_pos d z)))
  have spare : b + (z+1) ≤ (z+1)*u^r := by
    have big : b + 1 ≤ u^r := large.trans (Nat.le_self_pow (by omega) u)
    nlinarith [Nat.mul_le_mul_left (z+1) big]
  calc
    _ = 2*a*(c*u^r + (b+(z+1))) := by
      unfold trials Shard.groups Many.Exact.width
      dsimp only [u,c,a,b,Teach.capacity]
      ring
    _ ≤ 2*a*(c*u^r + (z+1)*u^r) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left spare _)
    _ = u ^ (r+1) := by
      rw [← add_mul,← mul_assoc,pow_succ',show 2*a*(c+(z+1)) = u from rfl]

theorem ready {m q k L W u r t : Nat} {R : Shard.Rule m q L W} {xs : Set (Trace m)}
    (ok : Shard.Buckets R k (r+2) xs) (pos : 0 < u) (bound : 0 < r → t*2 ≤ u^(r+1)) :
    Ready (Shard.plan R r u pos) k t {v | Eligible q k xs v} := by
  intro Y hit
  let X := clean q k ∘ Joint.combine k Y
  have inside (a) : X a ∈ Greedy.allowed xs := screened (hit _ _)
  have color := Filtered.proper pos bound (Shard.graph_symm R k X)
    ((ok.allowed (by omega)).colorable inside)
  apply wallet_iff.mpr
  intro i j edge same
  obtain ⟨group,tint⟩ := Prod.mk.inj (finProdFinEquiv.injective same)
  exact color i j ((Shard.graph_iff ..).mpr ⟨group,edge⟩) tint

variable {P : Nat → Suite} {bits m q N L W h : Nat → Nat}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (R : Shard.Rules bits m q N L W)

def task (r : Nat) : Tasks.Task bits m q N := fun z k u ↦ Shard.Buckets (R z k u) k (r+2)

def Supported (r : Nat) (err : Amount) : Prop :=
  Tasks.Supported J hh K e S f A (task R r) err

def Full (r : Nat) : Prop := Tasks.Full J hh K e f A (task R r)

def Bounded : Prop := ∃ r err, UniformSmall (magnitude err) ∧ Supported J hh K e S f A R r err

variable {J hh K e S f A R} {err : Amount} {r : Nat}

theorem Full.supported (ok : Full J hh K e f A R r) :
    Supported J hh K e S f A R r (fun _ _ ↦ 0) :=
  Tasks.Full.supported ok

theorem Full.bounded (ok : Full J hh K e f A R r) :
    Bounded J hh K e S f A R :=
  ⟨r,_,Teach.no_exceptions,ok.supported⟩

theorem Supported.total (ok : Supported J hh K e S f A R r err) :
    Filtered.Supported J hh K e S f A (Shard.fields R) (fun z ↦ L z*(r+2)) err := by
  intro z k hk upper
  obtain ⟨b,each,price⟩ := ok z k hk upper
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨xs,good,rare⟩ := each u
  exact ⟨_,Shard.Buckets.feasible good,rare⟩

theorem of_supported (ok : Filtered.Supported J hh K e S f A (Shard.fields R)
    (fun _ ↦ r+2) err) : Supported J hh K e S f A R r err := by
  intro z k hk upper
  obtain ⟨b,each,price⟩ := ok z k hk upper
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨xs,good,rare⟩ := each u
  exact ⟨_,Shard.buckets_of_feasible good,rare⟩

theorem Supported.attains (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (ok : Supported J hh K e S f A R r err) (d : Nat) :
    Attains J hh K e S f A (Shard.plans (Shard.Unary.clipped R) r d) d
      (Cap.amount q err) := by
  apply Tasks.Supported.attains lim ok
  intro z k u xs good
  exact ready (Shard.Unary.shrink good) (Shard.limit_pos m q L W r d z)
    (enough m q L W r d z (R z k u).pos)

variable (V : Shard.Meter.Programs R)
    (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)
    (pW : PolyBound W) (ok : Shard.Meter.Ready V)

def base : FixedCoins.Algorithms Nat bits m q N :=
  Shard.Unary.directory V pm pq pL pW ok

def directory : FixedCoins.Algorithms Nat bits m q N :=
  Meter.wrap pm pq (base V pm pq pL pW ok)

omit [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins] in
theorem sameTraining (r d : Nat) :
    SameTraining ((directory V pm pq pL pW ok) r d).plan J P h := by
  apply Meter.of_stable (C := Shard.plans (Shard.Unary.clipped R) r d)
  · intro z k
    funext u
    exact congrArg (fun k' ↦ Shard.plan (R z k' u) r _ (Shard.limit_pos m q L W r d z))
      (Cap.idempotent (q z+1) k).symm
  intro z k u a n X len
  exact Shard.Unary.label_eq _ a r (Shard.limit_pos m q L W r d z) len

theorem adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (rare : UniformSmall (magnitude err)) (support : Supported J hh K e S f A R r err) :
    Adequate (base V pm pq pL pW ok) J hh K e S f A :=
  fun d ↦ ⟨r,_,Cap.rare q rare,support.attains lim d⟩

theorem Bounded.adequate (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (support : Bounded J hh K e S f A R) : Adequate (base V pm pq pL pW ok) J hh K e S f A := by
  obtain ⟨r,err,rare,good⟩ := support
  exact Classes.adequate V pm pq pL pW ok lim rare good

theorem of_full (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (good : Full J hh K e f A R r) : Adequate (base V pm pq pL pW ok) J hh K e S f A :=
  Bounded.adequate V pm pq pL pW ok lim good.bounded

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.Classes
