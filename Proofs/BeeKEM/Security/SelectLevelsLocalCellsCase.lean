module

public import Proofs.BeeKEM.Security.SelectLevelsLocalCellsWeight

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Pinned

open EndFilter (Test wrap scored)
open Attention (Law eligible serves remaining sweep missed Single)
open FinalTests (event overdueTest missedTest)

variable {d : Target.Selectors m q} {u v : Spot.Test m q} {w : Nat → Nat} {z k a b : Nat}

variable (pm : PolyBound m) (pq : PolyBound q)

def region (d : Target.Selectors m q) (C : References m q) (G : Grouping m q) (j : Choice G) :=
  cell d G (missedTest pm pq d C) j

variable {s : Schedule q} {C : References m q} {G : Grouping m q}

theorem region_gate (j : Choice G) (z k : Nat) (t : Transcript (User (m z)))
    (yes : ((region pm pq d C G j).run z k t).value = true) :
    ((eligibleTest pm pq d).run z k t).value = true :=
  LocalCells.gate pm pq d C (cell_pass d G (missedTest pm pq d C) j z k t yes)

theorem flex_preserve (T : FlexCase P bits m q) (ok : FlexOnly s v T) (u : Spot.Test m q) :
    FlexOnly s v (selectFlex pq s u T) := by
  intro z j ids
  simp only [selectFlex,FinalTests.flex_player]
  exact EndFilter.preserved _ (ok z j ids)

theorem flex_region (T : FlexCase P bits m q) (j : Choice G)
    (yes : FlexOnly s (region pm pq T.d C G j) T) :
    FlexOnly s (eligibleTest pm pq T.d) T := by
  intro z a ids
  let F := (region pm pq T.d C G j).run z (s.win z)
  have eq : wrap F (flexPlayer T.player a z ids) = flexPlayer T.player a z ids :=
    yes z a ids
  exact (congrArg (wrap ((eligibleTest pm pq T.d).run z (s.win z))) eq.symm).trans
    ((EndFilter.absorb (region_gate pm pq (C := C) j z _) _).trans eq)

theorem raw_preserve (A : RawCase P bits m q) (ok : RawOnly s v A) (u : Spot.Test m q) :
    RawOnly s v (selectRaw pq s u A) := by
  intro z j
  simp only [selectRaw,FinalTests.raw_player]
  exact EndFilter.preserved _ (ok z j)

theorem raw_region (A : RawCase P bits m q) (j : Choice G)
    (yes : RawOnly s (region pm pq A.d C G j) A) :
    RawOnly s (eligibleTest pm pq A.d) A := by
  intro z a
  let F := (region pm pq A.d C G j).run z (s.win z)
  have eq : wrap F (rawPlayer q A.player a z) = rawPlayer q A.player a z :=
    yes z a
  exact (congrArg (wrap ((eligibleTest pm pq A.d).run z (s.win z))) eq.symm).trans
    ((EndFilter.absorb (region_gate pm pq (C := C) j z _) _).trans eq)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

def FlexTrial (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (d : Target.Selectors m q) (C : References m q) (G : Grouping m q) (a b : Nat) :=
  ∀ (j : Choice G) (T : FlexCase P bits m q), T.d = d →
    FlexOnly s (region pm pq d C G j) T →
    FlexHoldout hh S s T a b → Precise s a (flexKI S hh T.player)

def FlexRegional (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q), ∃ (C : References m q) (G : Grouping m q),
    ∀ a : Nat, ∃ b : Nat, FlexTrial pm pq hh S s d C G a b

theorem flex_trial_necessary (yes : Target.FlexTest hh S m q) :
    FlexTrial pm pq hh S s d C G a b :=
  fun _ T _ _ _ ↦ (yes T.d T.player T.fast T.before).schedule s.win s.pos a

theorem flex_regional_necessary (yes : Target.FlexTest hh S m q) :
    FlexRegional pm pq hh S := by
  intro d s
  exact ⟨References.empty m q,Ancestry.groups pm pq,
    fun _ ↦ ⟨0,flex_trial_necessary pm pq yes⟩⟩

def RawTrial (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q)
    (d : Target.Selectors m q) (C : References m q) (G : Grouping m q) (a b : Nat) :=
  ∀ (j : Choice G) (A : RawCase P bits m q), A.d = d →
    RawOnly s (region pm pq d C G j) A →
    RawHoldout hh S s A a b → Precise s a (rawKI S hh A.player q)

def RawRegional (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (d : Target.Selectors m q) (s : Schedule q), ∃ (C : References m q) (G : Grouping m q),
    ∀ a : Nat, ∃ b : Nat, RawTrial pm pq hh S s d C G a b

theorem raw_trial_necessary (yes : Target.RawTest hh S m q) :
    RawTrial pm pq hh S s d C G a b :=
  fun _ A _ _ _ ↦ (yes A.d A.player A.fast A.before).schedule s.win s.pos a

theorem raw_regional_necessary (yes : Target.RawTest hh S m q) :
    RawRegional pm pq hh S := by
  intro d s
  exact ⟨References.empty m q,Ancestry.groups pm pq,
    fun _ ↦ ⟨0,raw_trial_necessary pm pq yes⟩⟩

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
