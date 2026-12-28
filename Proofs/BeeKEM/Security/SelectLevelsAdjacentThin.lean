module

public import Proofs.BeeKEM.Security.SelectLevelsAdjacentPossible

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near pending)
open TracePlan (required)
open Cover (touched)
open Levels.Retention (Graded forced level want)
open Strata (above below debt)
open Exposure (fee)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {c u : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {A B : Seed m q h}
variable {F : CoveringArray.Table (Coord m q) W} {l : Fin h}

open TracePlan (members Regular Unseen CheckedOld)

def Small (b r y z : Nat) : Prop := y ≤ r ∧ z ≤ b*r ∨ z ≤ r ∧ y ≤ b*r

theorem offset_zero {y z : Nat} : offset b r y z = 0 ↔ Small b r y z := by
  unfold offset Small
  omega

def Thin (hh : 0 < h) (k R b r : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ d < h, fixed hh k i t d ≤ R → Small b r (rise hh i t d) (fall h k i t d)

def Hard (hh : 0 < h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ (Profile.entire m q).OutsideWallet t.log k ∧
    (¬ CheckedOld hh k i t ∨ ∃ G, Match hh k i t G ∧ G.card = R+1)

def Stable (hh : 0 < h) (k R r : Nat) (i : Slot q) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t → ¬ (Profile.entire m q).OutsideWallet t.log k →
    Regular i t ∧ ¬ Unseen i t ∧ (above hh i t 1).card ≤ R ∧
      (members i t).card ≤ r+(above hh i t 1).card+1 ∧ Exposure.limit q k t ≤ r

theorem thin_enough (thin : Thin hh k R b r i t) (possible : Possible hh k R i t) :
    Enough hh k R b r i t := by
  rcases possible with flat|⟨d,lt,le⟩
  · exact .inl flat
  exact .inr ⟨d,lt,by rw [price,offset_zero.mpr (thin _ lt le),add_zero]; exact le⟩

variable (run : Replay.RealLog q hh k t)
include run

theorem hard_pending (hard : Hard hh k R i t) : pending (catalog hh F) k R i t := by
  refine ⟨hard.1,fun hit ↦ ?_,hard.2.1⟩
  have possible' := (possible_iff run hit.full).mp (possible run hit)
  exact (hard.2.2.resolve_right possible') ((run.checked hard.1).mp hit.full)

theorem pending_iff (cover : Biased.Covers b r F) (thin : Thin hh k R b r i t) :
    pending (catalog hh F) k R i t ↔ Hard hh k R i t := by
  refine ⟨fun lost ↦ ⟨lost.1,lost.2.2,?_⟩,hard_pending run⟩
  apply or_iff_not_imp_right.mpr
  intro no yes
  have top := (run.checked lost.1).mpr yes
  exact lost.2.1 (pay run cover top (thin_enough thin ((possible_iff run top).mpr no)))

theorem member_count (hit : Screen.Accept k i.val t) (reg : Regular i t) :
    TracePlan.count hh i t + 1 = (members i t).card := by
  have eq : TracePlan.count hh i t + 1 = (members i t).card + (TracePlan.extra hh i t).card := by
    cases run with
    | mk K e f x y w B limit room inj =>
      exact TracePlan.exact_count hh K e f k i x y w B limit room inj hit.2.2
  simpa [TracePlan.extra,run.current hit reg] using eq

theorem stable_pay (hit : Screen.Accept k i.val t) (reg : Regular i t)
    (old : (above hh i t 1).card ≤ R) (size : (members i t).card ≤ r+(above hh i t 1).card+1)
    (leaks : Exposure.limit q k t ≤ r) : Enough hh k R 1 r i t := by
  have tight : Small 1 r (TracePlan.count hh i t - (above hh i t 1).card) (fee k i t).card := by
    rw [Small,one_mul]
    have count := member_count run hit reg
    exact .inl ⟨by omega,(Exposure.fee_le run).trans leaks⟩
  exact .inr ⟨0,hh,by rw [charge_zero run,offset_zero.mpr tight,add_zero]; exact old⟩

theorem no_pending (pos : 0 < k) (cover : Biased.Covers 1 r F) (ok : Stable hh k R r i t) :
    ¬ pending (catalog hh F) k R i t := by
  intro lost
  obtain ⟨reg,seen,old,size,leaks⟩ := ok lost.1 lost.2.2
  exact lost.2.1 (pay run cover ((run.full lost.1 reg pos).mpr seen)
    (stable_pay run lost.1 reg old size leaks))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Adjacent
