module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOrderTarget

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

def book (pm : PolyBound m) (pq : PolyBound q) (p : Flags m) : Policies.Rules m q where
  size _ := 1
  poly := PolyBound.const 1
  entry z _ _ := Instant.keep (p z) (q z)
  read z _ _ := Instant.Keep.reader (p z) (q z)
  fee := ⟨_,Instant.Keep.fee_poly pm pq,fun z _ _ _ ↦ Instant.Keep.within (p z) (q z)⟩

variable (pm : PolyBound m) (pq : PolyBound q) {p : Flags m}

theorem no_gap (d : Target.Selectors m q) {z} {t : Transcript (User (m z))}
    (ledger : Instant.Ledger (p z) (Reserve.ids (m z)) t) :
    ¬ (Reads.book pm pq p).gap d (Slice.clear d) z 1 t := by
  rintro ⟨⟨pos,_,run,no,hit⟩,miss⟩
  exact miss ⟨⟨0,by exact Nat.zero_lt_one⟩,(ledger.covers_iff run hit).mpr
    (Classical.byContradiction fun bad ↦ no ((Folded.Threshold.overdue_iff d pos run).mpr ⟨hit,bad⟩))⟩

theorem visible {z} {t : Transcript (User (m z))}
    (ledger : Instant.Ledger (p z) (Reserve.ids (m z)) t) :
    Instant.Ledger (p z) (Reserve.ids (m z)) (Public.visible t) :=
  ⟨ledger.registered,ledger.only,ledger.all⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable {S : Setup P bits} {hh : ∀ z, 0 < h z}

theorem flex_zero {T : FlexCase P bits m q} (ord : Flex p T.player) (z : Nat) :
    flexEvent hh S T ((Reads.book pm pq p).gap T.d (Slice.clear T.d)) z 1 = 0 := by
  let f : Transform (Draw (P z) (m z) (q z) (h z)) (bits z) := Derived.transform (S.enc z) (S.decode z)
  have le := Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z) f 1
    (flexPlayer T.player 0 z) (S.S z) ((Reads.book pm pq p).gap T.d (Slice.clear T.d) z 1)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ (fun b ω ↦ no_gap pm pq T.d
    (visible (p := p) ((ord z 0 _).ledger (generate _ _ _ (hh z) (S.K z) (S.e z)) f ω
      (fun _ ↦ b))))] at le
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm le bot_le)) (abs_nonneg _))

theorem raw_zero {A : RawCase P bits m q} (ord : Raw p q A.player) (z : Nat) :
    rawEvent hh S A ((Reads.book pm pq p).gap A.d (Slice.clear A.d)) z 1 = 0 := by
  have le := Replay.diff_le_mass (q := q z) (hh z) (S.K z) (S.e z) Data.unchanged 1
    (fun _ ↦ rawPlayer q A.player 0 z) (S.S z) ((Reads.book pm pq p).gap A.d (Slice.clear A.d) z 1)
  rw [Replay.event_zero _ _ _ _ _ _ _ _ (fun b ω ↦ no_gap pm pq A.d
    (visible (p := p) ((ord z 0).ledger (generate _ _ _ (hh z) (S.K z) (S.e z)) Data.unchanged ω
      (fun _ ↦ b))))] at le
  exact abs_eq_zero.mp (le_antisymm (ENNReal.ofReal_eq_zero.mp (le_antisymm le bot_le)) (abs_nonneg _))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
