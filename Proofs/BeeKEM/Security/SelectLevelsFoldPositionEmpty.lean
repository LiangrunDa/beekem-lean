module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPositionEvent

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

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

def single (u : Test m q) (d : Target.Selectors m q) : PublicEvent m := fun z k t ↦
  Screen.Accept k (d z).2.2.1.val t ∧ u z k (d z).2.2.2 (d z).2.2.1 t

theorem avoids {u : Test m q} {d : Target.Selectors m q} {t : Transcript (User (m z))}
    (one : Target.At (d z) 0 t.log) (yes : whole u z k t) :
    ¬ single u d z k (Public.visible t) := by
  rintro ⟨hit,bad⟩
  have part := yes (d z).2.2.2 (d z).2.2.1
  rw [Survives.Position.recovered one hit.1.2] at part
  exact part hit.2 bad

variable (pq : PolyBound q) {C : Check m q}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

def restricted (p : PublicEvent m) (u : Test m q) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ single u d z k t ∧ p z k t

theorem real {p : PublicEvent m} {u : Test m q} {d : Target.Selectors m q}
    (bound : RealSub q p (single u d)) : RealIff q p (restricted p u d) :=
  fun z k pos cap t run ↦ ⟨fun bad ↦ ⟨bound z k pos cap t run bad,bad⟩,And.right⟩

theorem flex_empty (T : FlexCase P bits m q) (p : PublicEvent m)
    (ok : Transfer.FlexFixed (condition pq C) s T.player) (z : Nat) :
    flexEvent hh S T (restricted p C.bad T.d) z (s.win z) = 0 := by
  let k := s.win z
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  let f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) :=
    Derived.transform (S.enc z) (S.decode z)
  let Y : Derived.Tagged (P z) (bits z) (m z) (q z) :=
    flexPlayer T.player 0 z
  have zero := Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z) f k Y (S.S z)
    (restricted p C.bad T.d z k)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ ?_] at zero
  · exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm zero bot_le)) (abs_nonneg _))
  intro bit ω ⟨bad,_⟩
  have yes := ok z 0 (Derived.tags ω.1) G f bit ω bad.1.1
  exact avoids (d := T.d) ((T.before z 0 (Derived.tags ω.1)).run G f k ω (fun _ ↦ bit)) yes bad

theorem raw_empty (A : RawCase P bits m q) (p : PublicEvent m)
    (ok : Transfer.RawFixed (condition pq C) s A.player) (z : Nat) :
    rawEvent hh S A (restricted p C.bad A.d) z (s.win z) = 0 := by
  let k := s.win z
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  let f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) :=
    Data.unchanged
  let Y : Derived.Tagged (P z) (bits z) (m z) (q z) :=
    fun _ ↦ rawPlayer q A.player 0 z
  have zero := Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z) f k Y (S.S z)
    (restricted p C.bad A.d z k)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ ?_] at zero
  · exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm zero bot_le)) (abs_nonneg _))
  intro bit ω ⟨bad,_⟩
  have yes := ok z 0 G f bit ω bad.1.1
  exact avoids (d := A.d) ((A.before z 0).run G f k ω (fun _ ↦ bit)) yes bad

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
