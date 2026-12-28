module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTransferMarked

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

open Pinned.Ancestry (audit)
open OperationTrace (Safe)

namespace Direct

namespace Multiple

open OperationTrace.Multiple (All)
open Phase.Private.Window
variable {D : Library m q} {t : Transcript (User (m z))}

variable (pm : PolyBound m) (pq : PolyBound q)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits}

theorem flex_empty (T : FlexCase P bits m q) (ok : Transfer.FlexFixed (checkAll pm pq D) s T.player) (z : Nat) :
    flexEvent hh S T (Direct.missed D T.d) z (s.win z) = 0 := by
  let k := s.win z
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  let f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) :=
    Derived.transform (S.enc z) (S.decode z)
  let Y : Derived.Tagged (P z) (bits z) (m z) (q z) :=
    flexPlayer T.player 0 z
  have zero := Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z) f k Y (S.S z)
    (Direct.missed D T.d z k)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ ?_] at zero
  · exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm zero bot_le)) (abs_nonneg _))
  intro bit ω bad
  exact bad.2 (ok z 0 (Derived.tags ω.1) G f bit ω bad.1.1 (T.d z).2.2.1 bad.1.2)

theorem raw_empty (A : RawCase P bits m q) (ok : Transfer.RawFixed (checkAll pm pq D) s A.player) (z : Nat) :
    rawEvent hh S A (Direct.missed D A.d) z (s.win z) = 0 := by
  let k := s.win z
  let G := generate (m z) (q z) (h z) (hh z) (S.K z) (S.e z)
  let f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) :=
    Data.unchanged
  let Y : Derived.Tagged (P z) (bits z) (m z) (q z) :=
    fun _ ↦ rawPlayer q A.player 0 z
  have zero := Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z) f k Y (S.S z)
    (Direct.missed D A.d z k)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ ?_] at zero
  · exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm zero bot_le)) (abs_nonneg _))
  intro bit ω bad
  exact bad.2 (ok z 0 G f bit ω bad.1.1 (A.d z).2.2.1 bad.1.2)

end Multiple

end Direct

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
