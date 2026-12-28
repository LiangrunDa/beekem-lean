module

public import Proofs.BeeKEM.Security.SelectLevelsShareLength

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

namespace Share

open Attention Concentration
open History (Tables Label region)

variable {d : Target.Selectors m q} {W : Law m} {p r : PublicEvent m}
    {C : References m q} {a b z k : Nat} {R U : Nat → Nat}
    {t : Transcript (User (m z))} {i : Tables m q z}

noncomputable def directory (W : Law m) (d : Target.Selectors m q) (b : Nat) : References m q :=
  ⟨_,(Attention.sweep W d b).poly,fun z k j ↦ entry W d z k
    (if j.val < length W d b z k then j.val else 0)⟩

noncomputable def gate (W : Law m) (d : Target.Selectors m q) (b : Nat) : Spot.Test m q :=
  ⟨fun z k _ ↦ ⟨decide (0 < length W d b z k),1⟩,_,PolyBound.const 1,
    fun _ _ _ _ _ _ ↦ le_rfl⟩

theorem lookup_iff :
    ((gate W d b).run z k t).value = true ∧ Spot.inBook d (directory W d b) z k t ↔
      ∃ i, large W d b z k i ∧ serves d z k i t := by
  simp only [gate,decide_eq_true_eq,Spot.inBook,directory,large_entry]
  constructor
  · rintro ⟨pos,j,yes⟩
    refine ⟨_,⟨if j.val < length W d b z k then j.val else 0,?_,rfl⟩,yes⟩
    split
    · assumption
    exact pos
  rintro ⟨_,⟨j,lt,rfl⟩,yes⟩
  refine ⟨Nat.zero_lt_of_lt lt,⟨j,lt.trans_le (length_le _ _ _ _ _)⟩,?_⟩
  simpa only [ite_eq_left lt] using yes

theorem piece (W : Law m) (d : Target.Selectors m q) (b : Nat) :
    Spot.piece d (directory W d b) (gate W d b) = high W d b := by
  funext z k t
  rw [Spot.piece,lookup_iff,← high_iff]

theorem high_fixed (W : Law m) (d : Target.Selectors m q) (b : Nat) :
    Admission.Fixed d (high W d b) := by
  refine ⟨directory W d b,fun z k _ _ t need ↦ ?_⟩
  have yes := need.1
  rw [← piece] at yes
  exact yes.2.2

end Share

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
