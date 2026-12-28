module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReachDiagonal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}

variable {cost : PublicEvent m → Nat → Nat → ℝ≥0∞}

theorem detectable_iff_local (pq : PolyBound q) : Detectable W d ↔ Local W d :=
  ⟨Detectable.local_of,fun h ↦ (h.directories pq).detectable pq⟩

theorem local_iff_directories (pq : PolyBound q) : Local W d ↔ Directories W d :=
  ⟨fun h ↦ h.directories pq,fun h ↦ (h.detectable pq).local_of⟩

def Visible (bits : Nat → Nat) (d : Target.Selectors m q)
    (cost : PublicEvent m → Nat → Nat → ℝ≥0∞) :=
  ∀ p : PublicEvent m, (∀ z k t, p z k t → event d z k t) →
    ¬ SmallOn bits (cost p) → ∃ c : Solo m q, ¬ SmallOn bits (cost (accepts d p c))

def Isolated (bits : Nat → Nat) (d : Target.Selectors m q)
    (cost : PublicEvent m → Nat → Nat → ℝ≥0∞) (p : PublicEvent m) :=
  (∀ z k t, p z k t → event d z k t) ∧
    ∀ B : Rules m q, SmallOn bits (cost (covered d p B))

def Solo.menu (c : Solo m q) : Rules m q where
  size _ := 1
  poly := PolyBound.const 1
  entry z k _ := (c.atWindow z k).policy
  read z k _ := (c.atWindow z k).read
  fee := by
    obtain ⟨u,poly,ok⟩ := c.fee
    exact ⟨u,poly,fun z k pos _ ↦ ok z k pos⟩

theorem Solo.eq_covered (c : Solo m q) (d : Target.Selectors m q) (p : PublicEvent m) :
    accepts d p c = covered d p c.menu := by
  funext z k t
  apply propext
  exact ⟨fun h ↦ ⟨h.1,⟨(0 : Fin 1),h.2⟩⟩,fun h ↦ ⟨h.1,h.2.choose_spec⟩⟩

variable (cmp : Compares q bits W cost)
include cmp

theorem isolated_iff (pq : PolyBound q) : Isolated bits d cost p ↔ Diffuse W d p := by
  constructor
  · intro yes
    refine ⟨yes.1,fun c ↦ cmp.small.mpr ?_⟩
    rw [c.eq_covered]
    exact yes.2 c.menu
  exact fun yes ↦ ⟨yes.1,fun B ↦ cmp.small.mp (yes.covered pq B)⟩

theorem visible_iff : Visible bits d cost ↔ Detectable W d := by
  constructor
  · intro yes p sub rare
    by_contra no
    obtain ⟨c,hi⟩ := yes p sub (mt cmp.small.mpr no)
    exact hi (cmp.small.mp (rare c))
  intro yes p sub large
  by_contra! no
  exact large (cmp.small.mp (yes p sub (fun c ↦ cmp.small.mpr (no c))))

theorem directories_iff :
    Directories W d ↔ ∃ R, Rules.Approx bits d cost R := by
  constructor
  · intro ok
    choose B few using ok
    exact ⟨fun a ↦ B (a+1),fun a ↦ cmp.down (few (a+1))⟩
  rintro ⟨R,few⟩ a
  exact ⟨R a,cmp.up (few a)⟩

theorem visible_iff_approx (pq : PolyBound q) :
    Visible bits d cost ↔ ∃ R, Rules.Approx bits d cost R :=
  (visible_iff cmp).trans ((detectable_iff_local pq).trans
    ((local_iff_directories pq).trans (directories_iff cmp)))

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
