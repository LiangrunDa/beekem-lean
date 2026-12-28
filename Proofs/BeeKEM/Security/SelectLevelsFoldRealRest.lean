module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNativeGoal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

variable {p : PublicEvent m}

def Restricted (D : Condition m q) (p : PublicEvent m) := RealSub q p (excluded D)

def restrictEvent (D : Condition m q) (p : PublicEvent m) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ excluded D z k t

theorem Restricted.real (small : Restricted D p) : RealIff q p (restrictEvent D p) :=
  fun z k pos le t run ↦ ⟨fun yes ↦ ⟨yes,small z k pos le t run yes⟩,And.left⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

theorem flex_empty (T : FlexCase P bits m q) (ok : FlexFixed D s T.player) (z : Nat) :
    flexEvent hh S T (restrictEvent D p) z (s.win z) = 0 := by
  let k := s.win z
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  let f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) :=
    Derived.transform (S.enc z) (S.decode z)
  let Y : Derived.Tagged (P z) (bits z) (m z) (q z) :=
    flexPlayer T.player 0 z
  have zero := Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z) f k Y (S.S z)
    (restrictEvent D p z k)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ ?_] at zero
  · exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm zero bot_le)) (abs_nonneg _))
  intro bit ω bad
  have yes := ok z 0 (Derived.tags ω.1) G f bit ω bad.2.1
  exact bad.2.2 ((D.rule z k).moves (OriginalBudget.to_visible _) yes)

theorem raw_empty (A : RawCase P bits m q) (ok : RawFixed D s A.player) (z : Nat) :
    rawEvent hh S A (restrictEvent D p) z (s.win z) = 0 := by
  let k := s.win z
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  let f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) :=
    Data.unchanged
  let Y : Derived.Tagged (P z) (bits z) (m z) (q z) :=
    fun _ ↦ rawPlayer q A.player 0 z
  have zero := Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z) f k Y (S.S z)
    (restrictEvent D p z k)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ ?_] at zero
  · exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm zero bot_le)) (abs_nonneg _))
  intro bit ω bad
  have yes := ok z 0 G f bit ω bad.2.1
  exact bad.2.2 ((D.rule z k).moves (OriginalBudget.to_visible _) yes)

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
