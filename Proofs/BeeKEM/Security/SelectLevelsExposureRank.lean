module

public import Proofs.BeeKEM.Security.SelectLevelsExposure

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Exposure

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Common.Pack (Labeling)
open Cover (touched)
open TracePlan (required)
open Strata (above below debt)
open LeafChoice (blocked)
open Scan (personalEvents issuedAfter lastAdd)

variable {t : Transcript (User m)} {i j : Slot q} {x b : User m} {s : View}
    {k R a l : Nat} {hh : 0 < h} {c u : Coord m q}

instance decidableLiveAt (t : Transcript (User m)) (x : User m) (s : View) (c : Coord m q) :
    Decidable (LiveAt t x s c) := by
  cases c with
  | inl _ => exact inferInstanceAs (Decidable (x = _))
  | inr j =>
    exact decidable_of_iff (j.val+1 ∈ s ∧ (x,j.val+1) ∈ Scan.updates t.log)
      (and_congr_right fun _ ↦ Scan.mem_updates)

def rank (t : Transcript (User m)) (x : User m) (s : View) (c : Coord m q) :=
  issuedAfter t.log s x (stamp t x s c)

theorem rank_lt (valid : LiveAt t x s c) (lt : stamp t x s u < stamp t x s c) :
    rank t x s c < rank t x s u := by
  unfold rank issuedAfter
  apply card_lt_card
  refine ⟨?_,fun sub ↦ ?_⟩
  · intro r mem
    obtain ⟨event,more⟩ := mem_filter.mp mem
    exact mem_filter.mpr ⟨event,lt.trans more⟩
  have yes := valid.personal ((Nat.zero_le _).trans_lt lt)
  exact lt_irrefl _ (mem_filter.mp (sub (mem_filter.mpr ⟨yes,lt⟩))).2

theorem rank_injective (run : Replay.RealLog q hh k t) (left : LiveAt t x s c)
    (right : LiveAt t x s u) (eq : rank t x s c = rank t x s u) : c = u := by
  apply injective run left right
  exact le_antisymm (le_of_not_gt fun gt ↦ (rank_lt left gt).ne eq)
    (le_of_not_gt fun gt ↦ (rank_lt right gt).ne eq.symm)

def wallet (q k : Nat) (t : Transcript (User m)) (x : User m) (s : View) :=
  univ.filter fun c : Coord m q ↦ LiveAt t x s c ∧ rank t x s c < k

theorem mem_wallet : c ∈ wallet q k t x s ↔ LiveAt t x s c ∧ rank t x s c < k := by
  rw [wallet,mem_filter,and_iff_right (mem_univ _)]

theorem wallet_bound (run : Replay.RealLog q hh k t) (x : User m) (s : View) :
    (wallet q k t x s).card ≤ k := by
  apply le_trans _ (card_range k).le
  apply card_le_card_of_injOn (rank t x s)
  · exact fun _ mem ↦ mem_range.mpr (mem_wallet.mp mem).2
  exact fun _ left _ right ↦ rank_injective run (mem_wallet.mp left).1 (mem_wallet.mp right).1

theorem initial_mem :
    Sum.inl b ∈ wallet q k t x s ↔
      x = b ∧ Scan.later t.log s x (lastAdd t.log s x) < k := by
  rw [mem_wallet,rank,stamp,Scan.after_adds]
  rfl

theorem row_mem :
    Sum.inr j ∈ wallet q k t x s ↔ j.val+1 ∈ s ∧
      Query.update x (j.val+1) ∈ t.log ∧ issuedAfter t.log s x (j.val+1) < k := by
  rw [mem_wallet,LiveAt,and_assoc]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Exposure
