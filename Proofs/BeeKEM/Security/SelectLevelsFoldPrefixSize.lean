module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPrefixWord
public import Proofs.BeeKEM.Security.CommonPackLabelMeter
public import Proofs.BeeKEM.Security.CostPosition

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {F : Mask m q} {i j : Slot q} {t : Transcript (User m)} {hh : 0 < h}

namespace Adaptive

open Finset
open Neighborhood (Coord)
open Cost (Tick ViewBound)

variable {a k N L : Nat}

namespace Prefix

open Public (boundary)

variable {r u : Transcript (User m)} {b c : Nat}
    {xs ys : List (Query (User m))} {x : Query (User m)}

open Common.Pack.Labeling.Cache (views views_iff views_steps pairing pairing_iff pairing_steps
  query query_iff query_steps pairPrice pairPrice_poly queryPrice)

structure Fits (q : Nat) (v : Word m a) : Prop where
  short : v.1.length ≤ q+1
  limit : ViewBound v.1 (q+1)
  graph : ∀ z, (v.2 z).card ≤ q+1

theorem fits (le : a ≤ q+1) (len : t.log.length ≤ q+1) (lim : ViewBound t.log (q+1)) :
    Fits q (word a t) := by
  have sub := shorter a t.log
  refine ⟨sub.length_le.trans len,fun x s leak ↦ lim x s (sub.mem leak),?_⟩
  intro z
  have inc : t.dag.past z.val ⊆ range z.val := fun _ h ↦ mem_range.mpr (t.dag.ranked h)
  exact (card_le_card inc).trans ((card_range _).trans_le ((Nat.le_of_lt_succ z.isLt).trans le))

theorem fits_real (le : a ≤ q+1) (run : Replay.RealLog q hh k t) :
    Fits q (word a t) := by
  cases run with
  | mk K e f x y w B limit room inj =>
    let D := generate m q h hh K e
    refine fits le (limit.length (D.derived f).game k w (x,y)) ?_
    rw [Data.adapt_run]
    exact Cost.Selected.live_views D (D.adapt_bound f k x w limit) k w (x,y)

def cut (a : Nat) : List (Query (User m)) → Tick (List (Query (User m)))
  | [] => ⟨[],1⟩
  | x :: xs =>
    if (Roster.item x).map Prod.fst = some a then ⟨[x],8⟩
    else
      let rest := cut a xs
      ⟨x :: rest.value,rest.steps+8⟩

theorem cut_value (a : Nat) (xs : List (Query (User m))) : (cut a xs).value = untilOp a xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [cut,untilOp]
    split <;> simp only [ih]

theorem cut_steps (len : xs.length ≤ b) : (cut a xs).steps ≤ b*8+1 := by
  apply le_trans _ (Nat.add_le_add_right (Nat.mul_le_mul_right 8 len) 1)
  clear len
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih =>
    rw [cut,List.length_cons,Nat.succ_mul]
    split <;> dsimp only <;> omega

end Prefix

end Adaptive

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Online
