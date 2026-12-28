module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed encode)
open LeafChoice (blocked)
open TracePlan (required)
open Names (mandatory mask)
open Intervals (bias bill sample mix)
open RowBox (roof)
open Density (Dense)
open Levels.Retention (want level Good)

variable {i j : Slot q} {hh : 0 < h} {k B L r : Nat} {t : Transcript (User m)}
    {A : Finset (User m)} {w : Intervals.Weight} {c : Seed m q h}
    {α : Type} [Fintype α]

open Names (untouched)

theorem separate_pow {D : Finset (User m)} (free : Disjoint A D) :
    Separator.fee A D ≤ (m+1)^min A.card D.card := by
  have many : A.card + D.card ≤ m+1 := by
    rw [← card_union_of_disjoint free]
    simpa only [User,Fintype.card_fin] using card_le_univ (A ∪ D)
  unfold Separator.fee
  rcases le_total A.card D.card with le|le
  · rw [min_eq_left le]
    exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left many _)
  rw [min_eq_right le,Nat.choose_symm_add]
  exact (Nat.choose_le_pow ..).trans (Nat.pow_le_pow_left many _)

theorem separate_count (good : Good (Evidence.byLog q h k t) i (required hh i t))
    (small : min (mandatory hh i t).card (blocked k t).card ≤ r) :
    separation hh k i t ≤ (m+1)^r :=
  (separate_pow (separated good)).trans (Nat.pow_le_pow_right (Nat.succ_pos _) small)

theorem mandatory_eq (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (reg : TracePlan.Regular i t) : mandatory hh i t = untouched i t := by
  ext b
  rw [Names.mem_mandatory,Names.initial_iff run hit reg]

theorem regular_fits (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (reg : TracePlan.Regular i t) (free : Disjoint (untouched i t) (blocked k t))
    (low : Separator.fee (untouched i t) (blocked k t) ≤ L)
    (paid : rowFee hh k i t ≤ B) :
    TracePlan.CheckedOld hh k i t ∧ enough q h k L B i t := by
  have yes := (Names.checked_iff run hit reg).mpr free
  have good := Retention.mandatory hh ((run.checked hit).mpr yes)
  exact ⟨yes,(enough_iff good paid).mpr (by rwa [separation,mandatory_eq run hit reg])⟩

theorem count_fits (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (reg : TracePlan.Regular i t) (free : Disjoint (untouched i t) (blocked k t))
    (small : min (untouched i t).card (blocked k t).card ≤ r)
    (few : (Activity.earlier i t).card ≤ L) :
    TracePlan.CheckedOld hh k i t ∧ enough q h k ((m+1)^r) ((3*h)^L) i t :=
  regular_fits run hit reg free ((separate_pow free).trans
    (Nat.pow_le_pow_right (Nat.succ_pos _) small)) ((row_height hh k i t).trans
    (Nat.pow_le_pow_right (by positivity) few))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows
