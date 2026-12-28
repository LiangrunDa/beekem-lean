module

public import Proofs.BeeKEM.Security.SelectLevelsOnePlayer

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

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {p : PublicEvent m}

open Registration

variable (pm : PolyBound m) (pq : PolyBound q)

variable {G : Grouping m q} {D : Target.Selectors m q → Spot.Test m q}

theorem cell_pass (d : Target.Selectors m q) (G : Grouping m q) (u : Spot.Test m q)
    (j : Choice G) (z k : Nat) (t : Transcript (User (m z)))
    (hit : ((cell d G u j).run z k t).value = true) :
    (u.run z k t).value = true :=
  ((Spot.testGroup_iff d u G _ true z k t).mp hit).1

def FlexGated (D : Target.Selectors m q → Spot.Test m q)
    (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (s : Schedule q) (T : FlexCase P bits m q), FlexOnly s (D T.d) T →
    Negligible (fun z ↦ flexKI S hh T.player z (s.win z))

include pq in
theorem flex_cells (D : Target.Selectors m q → Spot.Test m q) (G : Grouping m q) :
    FlexGated D hh S ↔ FlexCells G D hh S := by
  constructor
  · intro all s j T yes
    apply all s T
    intro z a ids
    let F := (cell T.d G (D T.d) j).run z (s.win z)
    have eq : wrap F (flexPlayer T.player a z ids) = flexPlayer T.player a z ids := yes z a ids
    exact (congrArg (wrap ((D T.d).run z (s.win z))) eq.symm).trans
      ((EndFilter.absorb (cell_pass _ _ _ j z _) _).trans eq)
  intro all s T yes
  obtain ⟨ε,small,low⟩ := flex_from_cells pq all T
  refine small.mono fun z ↦ ?_
  rw [flex_fixed s hh S T yes]
  exact low _ _ (s.pos z) (s.cap z)

def RawGated (D : Target.Selectors m q → Spot.Test m q)
    (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (s : Schedule q) (A : RawCase P bits m q), RawOnly s (D A.d) A →
    Negligible (fun z ↦ rawKI S hh A.player q z (s.win z))

include pq in
theorem raw_cells (D : Target.Selectors m q → Spot.Test m q) (G : Grouping m q) :
    RawGated D hh S ↔ RawCells G D hh S := by
  constructor
  · intro all s j A yes
    apply all s A
    intro z a
    let F := (cell A.d G (D A.d) j).run z (s.win z)
    have eq : wrap F (rawPlayer q A.player a z) = rawPlayer q A.player a z := yes z a
    exact (congrArg (wrap ((D A.d).run z (s.win z))) eq.symm).trans
      ((EndFilter.absorb (cell_pass _ _ _ j z _) _).trans eq)
  intro all s A yes
  obtain ⟨ε,small,low⟩ := raw_from_cells pq all A
  refine small.mono fun z ↦ ?_
  rw [raw_fixed s hh S A yes]
  exact low _ _ (s.pos z) (s.cap z)

end Pinned

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
