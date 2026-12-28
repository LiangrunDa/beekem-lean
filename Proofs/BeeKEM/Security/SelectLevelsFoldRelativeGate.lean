module

public import Proofs.BeeKEM.Security.SelectLevelsFoldReachGate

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

namespace Relative

open Pinned (Schedule Precise selectFlex selectRaw FlexOnly RawOnly)

variable (a b : Nat) (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m)
    (pm : PolyBound m) (pq : PolyBound q)

def heavy (z k : Nat) := 1 < (z:ℝ≥0∞)^a * (W z k).value (p z k)

def trim : PublicEvent m := fun z k t ↦ p z k t ∧ heavy a W p z k

noncomputable def bit (u : Nat → Nat → Prop) : Spot.Test m q := by
  classical
  exact ⟨fun z k _ ↦ ⟨decide (u z k),1⟩,_,PolyBound.const 1,fun _ _ _ _ _ _ ↦ le_rfl⟩

theorem bit_iff (u : Nat → Nat → Prop) (z k : Nat) (t : Transcript (User (m z))) :
    ((bit (m := m) (q := q) u).run z k t).value = true ↔ u z k := by
  simp [bit]

def power (a b : Nat) := a+(b+b)

noncomputable def screen : Spot.Test m q :=
  let B := choose W d pq (power a b)
  FinalTests.both (remainder pm pq d B) (bit (heavy a W (B.gap d (Slice.clear d))))

def tail : PublicEvent m :=
  (choose W d pq (power a b)).gap d (Slice.clear d)

theorem screen_on (z k t) (yes : ((screen a b W d pm pq).run z k t).value = true) :
    ((basis pm pq d).run z k t).value = true :=
  ((Cost.Tick.both_true _ _).mp ((Cost.Tick.both_true _ _).mp yes).1).1

theorem screen_iff :
    RealIff q (FinalTests.event (screen a b W d pm pq)) (trim a W (tail a b W d pq)) := by
  intro z k pos le t run
  let B := choose W d pq (power a b)
  have eq : FinalTests.event (screen a b W d pm pq) z k t ↔
      FinalTests.event (remainder pm pq d B) z k t ∧ heavy a W (tail a b W d pq) z k := by
    simp only [screen,FinalTests.event,EndFilter.scored,FinalTests.both,Cost.Tick.both_true,
      bit_iff,tail,B,and_assoc]
  rw [eq,remainder_iff pm pq d B z k pos le t run]
  rfl

theorem light_bound (z k : Nat) (no : ¬heavy a W p z k) :
    (z:ℝ≥0∞)^a * (W z k).value (p z k) ≤ 1 := le_of_not_gt no

end Relative

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
