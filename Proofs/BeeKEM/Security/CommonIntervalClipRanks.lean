module

public import Proofs.BeeKEM.Security.CommonIntervalClipShared
public import Proofs.BeeKEM.Security.CommonIntervalClipOffer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared

open Growing.RepeatedRecovery
open Growing.RepeatedRecovery.Broadcast.CommonRound (edge low high high_val low_val)
open Finset

variable {P : Suite} {q m k n h L p r : Nat} {a : User m}
    {t : Transcript (User m)} {start : User m → Bool} {use : Access m}

def thresholds (q L : Nat) (pos : 0 < L) : Rows q L :=
  ⟨fun r tag ↦ decide (tag.val ≤ r.val), pos⟩

def rank (L d : Nat) : Grouping.Labels q := fun i ↦
  let j := (i.val-d-2)/2
  if d < i.val ∧ j < L then ⟨j,by omega⟩ else Fin.last q

def columns (q L : Nat) :=
  insert (Fin.last q) (univ.filter (fun i : Slot q ↦ i.val < L))

theorem columns_size (q L : Nat) : (columns q L).card ≤ L+1 := by
  refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  refine le_trans ?_ (card_range L).le
  exact card_le_card_of_injOn Fin.val (fun _ h ↦ mem_range.mpr (mem_filter.mp h).2)
    fun _ _ _ _ eq ↦ Fin.ext eq

theorem per_rank (L d : Nat) (i : Slot q) : rank L d i ∈ columns q L := by
  simp only [rank, columns]
  split
  · rename_i h
    exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,h.2⟩)
  exact mem_insert_self _ _

theorem ranked (room : edge p r ≤ q+1) (lt : r < L) (i : Slot q) :
    (rank L (p+1) i).val ≤ r ↔ p+2 ≤ i.val ∧ i ≤ high q p r := by
  have top := high_val room
  unfold edge Growing.RepeatedRecovery.target at top
  rw [Fin.le_iff_val_le_val]
  simp only [rank]
  split <;> simp only [Fin.val_last] <;> omega

theorem interval (mark : User m → Bool) (room : edge p r ≤ q+1) (lt : r < L) :
    (suffix (rank L (p+1)) mark (p+1)).mask
      ((thresholds q L (Nat.zero_lt_of_lt lt)).entry ⟨r,lt⟩) =
        Span.piece mark (p+2) (high q p r) := by
  refine congrArg₂ Mask.mk rfl (funext fun i ↦ ?_)
  change ((suffix (rank L (p+1)) mark (p+1)).mask
    ((thresholds q L (Nat.zero_lt_of_lt lt)).entry ⟨r,lt⟩)).row i =
      (Span.piece mark (p+2) (high q p r)).row i
  rw [Bool.eq_iff_iff, suffix_row, Span.row]
  simp only [thresholds,decide_eq_true_eq, ranked room lt]
  exact and_iff_right_of_imp fun h ↦ (Nat.le_succ _).trans h.1

theorem round_mask (a : User m) (room : edge p r ≤ q+1) (lt : r < L) :
    (suffix (rank L (p+1)) (Span.others a) (p+1)).mask
      ((thresholds q L (Nat.zero_lt_of_lt lt)).entry ⟨r,lt⟩) =
        (Broadcast.CommonRound.menu a p r q).mask 0 := by
  rw [interval _ room lt, ← (Span.alignment room).2, Span.endings, Span.ends_at,
    max_eq_right (Nat.le_succ _)]

variable {D : Data (User m) (Draw P m q h) P n} {f : Transform (Draw P m q h) n}
    {x : Draw P m q h} {A : Derived.Tagged P n m q}

theorem rank_offers (run : Span.Seen D f x k A a r t) (lt : r < L)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    offers (menus (thresholds q L (Nat.zero_lt_of_lt lt)) (rank L) m)
      (all m) k (fun _ ↦ Span.others a) (fun _ ↦ Span.counter P n m) D f A x t := by
  obtain ⟨p, summary, room, trace⟩ := run
  refine ⟨⟨r,lt⟩,?_⟩
  simp only [summary, menus, Rows.at, round_mask a room lt]
  exact trace.valid room log safe

theorem rank_dense (run : Span.Seen D f x k A a r t) (lt : r < L)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    meets (abundant (pool (rank (q := q) L) m) (2^(L+1)) k (all m)) k
      (fun _ ↦ Span.others a) (fun _ ↦ Span.counter P n m) D f A x t := by
  obtain ⟨p, summary, room, trace⟩ := run
  simp only [meets, summary, abundant, pool]
  apply dense_of_labels (columns_size q L) (fun i _ ↦ per_rank _ _ i)
    (v := (thresholds q L (Nat.zero_lt_of_lt lt)).entry ⟨r,lt⟩)
  rw [round_mask a room lt]
  exact trace.valid room log safe

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto.Shared
