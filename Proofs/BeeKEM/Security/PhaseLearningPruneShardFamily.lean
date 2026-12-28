module

public import Proofs.BeeKEM.Security.PhaseLearningPruneShard
public import Proofs.BeeKEM.Security.PhaseCostMany

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open HeldOut (Trace)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount)

abbrev Rules (bits m q N L W : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Rule (m z) (q z) (L z) (W z)

variable {bits m q h N L W : Nat → Nat}

def fromTeach (C : Teach.Plans bits m q N L W) : Rules bits m q N L W :=
  fun z k a ↦ ofTeach (C z k a)

def fields (R : Rules bits m q N L W) : Fields bits m q N W :=
  fun z k a ↦ (R z k a).field

def limit (m q L W : Nat → Nat) (r d z : Nat) :=
  2 * scale d z * (Teach.capacity (m z) (q z) (L z*(r+2)) (W z) + (z+1))

def groups (m q L W : Nat → Nat) (r d z : Nat) :=
  L z * Many.Exact.width r (limit m q L W r d z)

theorem limit_pos (m q L W : Nat → Nat) (r d z : Nat) :
    0 < limit m q L W r d z :=
  Nat.mul_pos (Nat.mul_pos (by decide) (scale_pos d z)) (Nat.succ_pos _)

theorem enough (m q L W : Nat → Nat) (r d z : Nat) :
    trials m q (groups m q L W r d) W d z * 2 ≤ (limit m q L W r d z)^(r+1) := by
  let u := limit m q L W r d z
  let c := Teach.capacity (m z) (q z) (L z*(r+2)) (W z)
  let a := scale d z
  have big : 1 ≤ u^r := Nat.pow_pos (limit_pos m q L W r d z)
  calc
    _ = 2 * a * (c*u^r + (z+1)) := by
      unfold trials groups Many.Exact.width
      dsimp only [u,c,a,Teach.capacity]
      ring
    _ ≤ 2 * a * (c*u^r + (z+1)*u^r) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ big) _)
    _ = u ^ (r+1) := by
      rw [← add_mul,← mul_assoc,pow_succ',show 2*a*(c+(z+1)) = u from rfl]

theorem limit_poly (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)
    (pW : PolyBound W) (r d : Nat) : PolyBound (limit m q L W r d) := by
  have id : PolyBound (fun z ↦ z) := ⟨1,0,by simp⟩
  have p : PolyBound (scale d) :=
    (Learning.trials_poly (PolyBound.const 1) d).add (PolyBound.const 1)
  have sizes := Teach.capacity_poly pm pq (pL.mul (PolyBound.const (r+2))) pW
  exact ((PolyBound.const 2).mul p).mul (sizes.add (id.add (PolyBound.const 1)))

theorem groups_poly (pm : PolyBound m) (pq : PolyBound q) (pL : PolyBound L)
    (pW : PolyBound W) (r d : Nat) : PolyBound (groups m q L W r d) :=
  pL.mul ((PolyBound.const (r+2)).mul (Many.Meter.pow_poly (limit_poly pm pq pL pW r d) r))

def plans (R : Rules bits m q N L W) (r d : Nat) :
    Plans bits m q N (groups m q L W r d) W :=
  fun z k a ↦ plan (R z k a) r _ (limit_pos m q L W r d z)

variable {P : Nat → Suite}
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable (J : Cuts q N) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (R : Rules bits m q N L W)

def Supported (r : Nat) (err : Amount) : Prop :=
  ∀ z k, 1 ≤ k → ∃ b : Seeds bits q N z → ℝ,
    (∀ u, ∃ pool : Set (Trace (m z)), Buckets (R z k u) k (r+2) pool ∧
      (law (draws (S z) (m z) (q z) (h z)) (uniform (bits z))).real
        {ω | ¬ Joint.Eligible k pool (Joint.outputs J hh K e f A z k u ω)} ≤ b u) ∧
    mean b ≤ err z k

def Full (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ u, Buckets (R z k u) k (r+2)
    (Joint.scored k (Joint.outputs J hh K e f A z k u))

variable {J hh K e S f A R} {r : Nat} {err : Amount}

theorem Full.supported (ok : Full J hh K e f A R r) :
    Supported J hh K e S f A R r (fun _ _ ↦ 0) := by
  intro z k hk
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let a := Joint.outputs J hh K e f A z k u
    refine ⟨_,ok z k hk u,?_⟩
    have nil : {ω | ¬Joint.Eligible k (Joint.scored k a) (a ω)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω miss ↦ miss (Joint.contains_pair k a ω)
    exact le_of_eq ((congrArg (Measure.real _) nil).trans measureReal_empty)
  · rw [mean_const ((J z).nonempty (bits z))]

theorem Supported.attains (ok : Supported J hh K e S f A R r err) (d : Nat) :
    Attains J hh K e S f A (plans R r d) d err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨_,task.ready (limit_pos m q L W r d z) (enough m q L W r d z),rare⟩

theorem Supported.total (ok : Supported J hh K e S f A R r err) :
    Prune.Supported J hh K e S f A (fields R) (fun z ↦ L z*(r+2)) err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨_,task.feasible,rare⟩

theorem of_supported (ok : Prune.Supported J hh K e S f A (fields R) (fun _ ↦ r+2) err) :
    Supported J hh K e S f A R r err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨_,buckets_of_feasible task,rare⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard
