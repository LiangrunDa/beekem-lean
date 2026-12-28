module

public import Proofs.BeeKEM.Security.SelectLevelsClockMarkGame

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

open Pinned (Schedule Tokens)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (ok : S.Fast) (small : Negligible S.honestError)

include pm pq room ok

def FlexReports (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (s : Schedule q) (j : Tokens m q) (T : FlexCase P bits m q),
    Pinned.FlexWitnessed hh S s j T → Negligible (fun z ↦ flexKI S hh T.player z (s.win z))

section
variable (secure : Paper.Menu.Core S q reveal (flexWallet (.initial m q) (Varying.positive q) S))
include secure

theorem flex_report_test :
    Target.FlexTest hh S m q ↔ FlexReports (m := m) (q := q) hh S := by
  refine ⟨fun yes s _ T _ ↦ (yes T.d T.player T.fast T.before).schedule s.win s.pos,?_⟩
  intro okReports
  have single : Pinned.FlexCells (Pinned.clocks pm pq) (Pinned.clockTest pq) hh S :=
    fun s j T yes ↦ okReports s _ T (Pinned.flex_witnessed pm pq s j T yes)
  apply (flex_clock_test pm pq room ok secure).mpr
  intro T
  rw [← Pinned.clock_event pq]
  exact Pinned.flex_from_cells pq single T

include ph small in
theorem flex_report_all :
    FlexAll hh S m q ↔ FlexReports (m := m) (q := q) hh S :=
  (Target.flex_all pm ok.bits pq ph room small).trans
    (flex_report_test pm pq room ok secure)

end

def RawReports (hh : ∀ z, 0 < h z) (S : Setup P bits) :=
  ∀ (s : Schedule q) (j : Tokens m q) (A : RawCase P bits m q),
    Pinned.RawWitnessed hh S s j A → Negligible (fun z ↦ rawKI S hh A.player q z (s.win z))

section
variable (secure : Paper.Menu.Core S q reveal (rawWallet (.initial m q) (Varying.positive q) S))
    (extra : ∀ A, RandomBits.Unary.Root S.S S.T q S.e
      (walletRoot (.initial m q) (Varying.positive q) S A))
include secure extra

theorem raw_report_test :
    Target.RawTest hh S m q ↔ RawReports (m := m) (q := q) hh S := by
  refine ⟨fun yes s _ A _ ↦ (yes A.d A.player A.fast A.before).schedule s.win s.pos,?_⟩
  intro okReports
  have single : Pinned.RawCells (Pinned.clocks pm pq) (Pinned.clockTest pq) hh S :=
    fun s j A yes ↦ okReports s _ A (Pinned.raw_witnessed pm pq s j A yes)
  apply (raw_clock_test pm pq room ok secure extra).mpr
  intro A
  rw [← Pinned.clock_event pq]
  exact Pinned.raw_from_cells pq single A

include ph small in
theorem raw_report_all :
    RawAll hh S m q ↔ RawReports (m := m) (q := q) hh S :=
  (Target.raw_all pm ok.bits pq ph room small).trans
    (raw_report_test pm pq room ok secure extra)

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
