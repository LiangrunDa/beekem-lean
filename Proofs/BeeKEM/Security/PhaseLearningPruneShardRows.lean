module

public import Proofs.BeeKEM.Security.PhaseLearningPruneShardMenuFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard

open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open HeldOut (Trace)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide.Select.Lottery.Retry (mean mean_const)
open Phase.Auto (Cuts)
open Residual (Amount)

namespace Menu

open Neighborhood (Coord)
open Pack (throughRow)

variable {m q W k : Nat} {pool : Set (Trace m)} {F : Feature m q W}

def tag (F : Feature m q W) (j : Wide.Slot q) (x : Trace m) :=
  F.get j (throughRow j x.log)

def byRow (F : Feature m q W) : Menu m q W W (q+1) :=
  ⟨Nat.zero_lt_of_lt (F.get 0 []).isLt,0,F,tag F⟩

def Separated (F : Feature m q W) (k : Nat) (pool : Set (Trace m)) : Prop :=
  ∃ j : Wide.Slot q, ∃ b : pool → Bool,
    ∀ x y : pool, tag F j x = tag F j y → edge F k x y = true → b x ≠ b y

theorem separated_iff :
    Separated F k pool ↔ ∃ j, Buckets ((byRow F).rule j) k 2 pool := by
  constructor
  · rintro ⟨j,b,separate⟩
    refine ⟨j,buckets_iff.mpr ⟨fun x ↦ if b x then 1 else 0,?_⟩⟩
    intro x y same hit
    have ne := separate x y same hit
    cases hx : b x <;> cases hy : b y <;> simp_all
  · rintro ⟨j,h⟩
    obtain ⟨c,valid⟩ := buckets_iff.mp h
    refine ⟨j,fun x ↦ decide ((c x).val = 0),?_⟩
    intro x y same hit eq
    have ne := valid x y same hit
    have h := Bool.eq_iff_iff.mp eq
    simp only [decide_eq_true_eq] at h
    omega

def Located (F : Feature m q W) (k : Nat) (pool : Set (Trace m)) : Prop :=
  (∀ x ∈ pool, Possible q k x) ∧
  ∃ j : Wide.Slot q, ∀ i : Fin W, ∃ c : Coord m q,
    ∀ x ∈ pool, ∀ y ∈ pool, tag F j x = i → tag F j y = i → edge F k x y = true →
      clash F k x y c = true ∨ clash F k y x c = true

theorem clash_ne {x y : Trace m} {c : Coord m q}
    (possible : Possible q k x) (hit : clash F k x y c = true) :
    (Joint.limits F k x).low c ≠ (Joint.limits F k y).low c := by
  have sound := (Joint.sound_iff (F := F) x).mpr possible
  simp only [clash,Bool.and_eq_true,Bool.not_eq_true'] at hit
  intro eq
  exact Bool.noConfusion ((sound c (eq.trans hit.1.1)).symm.trans hit.2)

theorem Located.separated (ok : Located F k pool) : Separated F k pool := by
  obtain ⟨possible,j,seen⟩ := ok
  choose coord cover using seen
  refine ⟨j,fun x ↦ (Joint.limits F k x).low (coord (tag F j x)),?_⟩
  intro x y same hit
  dsimp only
  rw [same]
  rcases cover _ x x.2 y y.2 same rfl hit with left | right
  · exact clash_ne (possible x x.2) left
  · exact (clash_ne (possible y y.2) right).symm

theorem separated_of_distinct {j : Wide.Slot q}
    (ok : ∀ x y : pool, tag F j x = tag F j y → edge F k x y = false) :
    Separated F k pool := by
  refine ⟨j,fun _ ↦ false,?_⟩
  intro x y same hit
  exact Bool.noConfusion ((ok x y same).symm.trans hit)

variable {bits m q N W : Nat → Nat}

def rows (F : Fields bits m q N W) :
    Menus bits m q N W W (fun z ↦ q z+1) := fun z k a ↦ byRow (F z k a)

theorem row_size (m q W : Nat → Nat) (d z : Nat) :
    groups m q W W 0 d z = W z*2 := by
  rw [groups,Many.Exact.width_zero]

variable {P : Nat → Suite} {h : Nat → Nat} {hh : ∀ z, 0 < h z}
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {J : Cuts q N}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q} {F : Fields bits m q N W}

theorem full_rows_iff :
    Full J hh K e f A (rows F) 0 ↔
      ∀ z k, 1 ≤ k → ∀ u, Separated (F z k u) k
        (Joint.scored k (Joint.outputs J hh K e f A z k u)) := by
  simp only [Full,rows,separated_iff]

theorem full_of_located (ok : ∀ z k, 1 ≤ k → ∀ u, Located (F z k u) k
    (Joint.scored k (Joint.outputs J hh K e f A z k u))) :
    Full J hh K e f A (rows F) 0 :=
  full_rows_iff.mpr fun z k hk u ↦ (ok z k hk u).separated

end Menu

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Shard
