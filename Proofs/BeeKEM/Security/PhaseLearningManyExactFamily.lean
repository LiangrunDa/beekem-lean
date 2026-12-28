module

public import Proofs.BeeKEM.Security.PhaseLearningManyExact
public import Proofs.BeeKEM.Security.PhaseLearningManyFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Exact

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Phase.Auto (Cuts)
open HeldOut (Trace)
open Pack (Labeling)
open Residual (Amount)

variable {m q W n t k r u : Nat} {R : Rule m q W}
    {Y : Fin n → Trace m} {pool : Set (Trace m)}

def plan (R : Rule m q W) (r u : Nat) (pos : 0 < u) : Plan m q (width r u) W where
  pos := width_pos r pos
  field := R.field
  label k t v := color r u pos t (R.edge k t v)

theorem fits (ok : Task R k (r+1) Y) (pos : 0 < u) (bound : n ≤ u^(r+1)) :
    Greedy.Fits R.field k Y ((plan R r u pos).label k n Y) :=
  ok.valid _ _ (proper pos bound ok.symm ok.witness)

theorem works (ok : On R k (r+1) pool) (pos : 0 < u) (bound : t*2 ≤ u^(r+1)) :
    Diagonal.Works k (plan R r u pos) t {v | Joint.Eligible k pool v} := by
  intro v inside
  apply (Labeling.check_iff _ _).mpr
  exact fits (ok _ (Joint.combine k v) (fun a ↦ Greedy.screened (inside _ _))) pos bound

variable {bits m q N W : Nat → Nat}

def groups (m q W : Nat → Nat) (r d z : Nat) := width r (limit m q W (r+1) d z)

theorem groups_pos (m q W : Nat → Nat) (r d z : Nat) : 0 < groups m q W r d z :=
  width_pos r (limit_pos m q W (r+1) d z)

theorem factor (m q W : Nat → Nat) (r d z : Nat) :
    Many.groups m q W (r+1) d z = limit m q W (r+1) d z * groups m q W r d z :=
  saves r _

theorem saved_trials (m q W : Nat → Nat) (r d z : Nat) :
    trials m q (Many.groups m q W (r+1) d) W d z =
      trials m q (groups m q W r d) W d z +
      scale d z * (limit m q W (r+1) d z - 1) *
        Teach.capacity (m z) (q z) (groups m q W r d z) (W z) := by
  have add : limit m q W (r+1) d z = 1+(limit m q W (r+1) d z-1) := by
    have pos := limit_pos m q W (r+1) d z
    omega
  unfold trials Teach.capacity
  rw [factor]
  conv => lhs; rw [add]
  ring

theorem enough (m q W : Nat → Nat) (r d z : Nat) :
    trials m q (groups m q W r d) W d z * 2 ≤ (limit m q W (r+1) d z)^(r+1) := by
  let u := limit m q W (r+1) d z
  let c := Teach.capacity (m z) (q z) (r+2) (W z)
  let a := scale d z
  have big : 1 ≤ u^r := Nat.pow_pos (limit_pos m q W (r+1) d z)
  calc
    _ = 2 * a * (c*u^r + (z+1)) := by
      unfold trials groups width
      dsimp only [u,c,a,Teach.capacity]
      ring
    _ ≤ 2 * a * (c*u^r + (z+1)*u^r) :=
      Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ big) _)
    _ = u ^ (r+1) := by
      rw [← add_mul,← mul_assoc,pow_succ',show 2*a*(c+(z+1)) = u from rfl]

theorem groups_poly (pm : PolyBound m) (pq : PolyBound q) (pwf : PolyBound W)
    (r d : Nat) : PolyBound (groups m q W r d) :=
  Cost.poly_of_le (Many.groups_poly pm pq pwf (r+1) d) fun z ↦ by
    rw [factor]
    exact Nat.le_mul_of_pos_left _ (limit_pos m q W (r+1) d z)

def plans (R : Rules bits m q N W) (r d : Nat) :
    Plans bits m q N (groups m q W r d) W :=
  fun z k a ↦ plan (R z k a) r _ (limit_pos m q W (r+1) d z)

variable {P : Nat → Suite} [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {h : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit} {J : Cuts q N}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {R : Rules bits m q N W} {err : Amount}

theorem attains (ok : Supported J hh K e S f A R (r+1) err) (d : Nat) :
    Diagonal.Attains J hh K e S f A (plans R r d) d err := by
  intro z k hk
  obtain ⟨b,each,price⟩ := ok z k hk
  refine ⟨b,fun u ↦ ?_,price⟩
  obtain ⟨pool,task,rare⟩ := each u
  exact ⟨_,works task (limit_pos m q W (r+1) d z) (enough m q W r d z),rare⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Exact
