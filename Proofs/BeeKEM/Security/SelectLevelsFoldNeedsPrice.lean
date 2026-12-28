module

public import Proofs.BeeKEM.Security.SelectLevelsFoldNeedsMix

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single

variable {P : Suite} {n m q h : Nat} {U R σ Ω : Type} {d j k u v : Nat}
    {t r : Transcript (User m)} {i : Slot q} {hh : 0 < h}

open Finset
open Storage (rows due due_iff)
open TracePlan (required)
variable {a b : Slot q} {x y : User m} {B : Storage.Table m q}
    {M : Profile m (Reserve.big m q)} {N L : Nat}

variable {C : Storage.Table m q} {s : Finset (Slot q)}
    {F : Fin N → Storage.Table m q}

theorem total_le (free : Disjoint (errors B h k i t) (errors C h k i t)) :
    (errors B h k i t).card + (errors C h k i t).card ≤ i.val := by
  rw [← card_union_of_disjoint free,← Fin.card_Iio i]
  apply card_le_card
  intro r mem
  rcases mem_union.mp mem with left | right
  · exact mem_Iio.mpr (mem_errors.mp left).1
  exact mem_Iio.mpr (mem_errors.mp right).1

def middle (n : Nat) := n.choose (n/2)

theorem below (le : i.val ≤ N) (free : Disjoint (errors B h k i t) (errors C h k i t)) :
    Separator.fee (errors B h k i t) (errors C h k i t) ≤ middle N :=
  (Nat.choose_le_choose _ ((total_le free).trans le)).trans (Nat.choose_le_middle ..)

theorem near (R : Nat) (low : (errors B h k i t).card ≤ R)
    (free : Disjoint (errors B h k i t) (errors C h k i t)) :
    Separator.fee (errors B h k i t) (errors C h k i t) ≤ (q+1)^R :=
  (Nat.choose_le_pow ..).trans ((Nat.pow_le_pow_left
    ((total_le free).trans i.isLt.le) _).trans
    (Nat.pow_le_pow_right (Nat.succ_pos q) low))

def both (F : Fin N → Storage.Table m q) (u : Fin (N+N)) : Storage.Table m q :=
  Fin.addCases F (fun r ↦ flip (F r)) u

theorem Heavy.cost (high : Heavy (both F) h L k i t)
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (clear : ¬ Locked h k i t) (u : Fin N) :
    L < Separator.fee (errors (F u) h k i t) (errors (flip (F u)) h k i t) := by
  have le := high (Fin.castAdd N u) (Fin.natAdd N u)
  simp only [both,Fin.addCases_left,Fin.addCases_right] at le
  exact le (clean_flip log hit clear _)

theorem Heavy.far (high : Heavy (both F) h L k i t)
    (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (clear : ¬ Locked h k i t) (u : Fin N) (R : Nat) (limit : (q+1)^R ≤ L) :
    R < (errors (F u) h k i t).card :=
  lt_of_not_ge fun low ↦ (high.cost log hit clear u).not_ge
    ((near R low (clean_flip log hit clear _)).trans limit)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.OperationTrace
