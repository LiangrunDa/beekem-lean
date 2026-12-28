module

public import Proofs.BeeKEM.Security.CommonIntervalClipSpan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span

variable {m q k cut start : Nat} {t : Transcript (User m)} {use : Access m}
    {mark : User m → Bool} {lo hi i j : Slot q} {x : User m} {u : Option (User m)}

def Active (mark : User m → Bool) (start : Nat) (hi : Slot q)
    (t : Transcript (User m)) : Prop :=
  ∀ i : Slot q, start ≤ i.val → i ≤ hi →
    (∀ b, RosterInitial t.dag t.log i b → mark b = true) ∧
      ∀ j, RosterRow t.dag t.log i j → start ≤ j.val

theorem active_iff :
    Active mark start hi t ↔ (piece mark start hi).Rostered t.dag t.log := by
  constructor
  · intro ok i yes
    obtain ⟨later, before⟩ := row.mp yes
    obtain ⟨init, new⟩ := ok i later before
    exact ⟨init, fun j edge ↦ row.mpr ⟨new j edge, edge.lt.le.trans before⟩⟩
  · intro ok i later before
    obtain ⟨init, new⟩ := ok i (row.mpr ⟨later, before⟩)
    exact ⟨init, fun j edge ↦ (row.mp (new j edge)).1⟩

theorem Active.of_updates
    (fresh : ∀ i : Slot q, start ≤ i.val → i ≤ hi →
      ∀ a, Query.update a (i.val+1) ∈ t.log → ∀ b, b ≠ a →
        Roster.source t.dag t.log (i.val+1) b ≠ none →
        (mark b = false → Entered t.log (t.dag.past (i.val+1)) b →
          Renewed t.log (t.dag.past (i.val+1)) b) ∧
        ∀ j : Slot q, j.val < start → j.val+1 ∈ t.dag.past (i.val+1) →
          Query.update b (j.val+1) ∈ t.log →
          Roster.source t.dag t.log (i.val+1) b = some none ∨
            ∃ e ∈ t.dag.past (i.val+1), start < e ∧ Query.update b e ∈ t.log) :
    Active mark start hi t := by
  intro r later before
  constructor
  · rintro b ⟨⟨a, up, ne, entered, old⟩, src⟩
    exact Bool.eq_true_of_not_eq_false fun no ↦
      old ((fresh r later before a up b ne (by simp [src])).1 no entered)
  · rintro l ⟨a, b, up, ne, past, issued, last, src⟩
    apply le_of_not_gt
    intro old
    obtain ⟨e, seen, gt, update⟩ := ((fresh r later before a up b ne (by simp [src])).2
      l old past issued).resolve_left (by simp [src])
    exact (Nat.lt_of_le_of_lt old gt).not_ge (last.2 e (Finset.mem_insert_of_mem seen) update)

theorem valid_iff (top : Interval.Latest use t.log hi) :
    ValidMask use k t (piece mark lo.val hi) ↔
      Interval.After use t.log lo ∧ Active mark lo.val hi t ∧
        (piece mark lo.val hi).OutsideWallet t.log k := by
  rw [active_iff]
  exact ⟨fun h ↦ ⟨fun j hit ↦ (row.mp (h.1 j hit)).1, h.2⟩, fun h ↦
    ⟨fun j hit ↦ row.mpr ⟨h.1 _ hit, top.last _ hit⟩, h.2⟩⟩

theorem receipts_of_views
    (views : ∀ b s, Query.compromise b s ∈ t.log →
      (mark b = false ∧ Select.Interval.Before t.log (start+1) b s) ∨
      ∃ c, Timing.Checkpoint t.log c ∧ Select.Interval.Delivered t.log c b s ∧
        ∀ j : Slot q, start ≤ j.val → j ≤ hi → j.val+1 ∈ s →
          Query.update b (j.val+1) ∈ t.log → c ∉ t.dag.past (j.val+1)) :
    Receipts (piece mark start hi) t := by
  intro b s leak
  rcases views b s leak with ⟨exempt, prior⟩ | ⟨c, pt, recv, next⟩
  · exact ⟨fun yes ↦ (Bool.false_ne_true (exempt.symm.trans yes)).elim,
      fun j yes seen up ↦ ((prior _ seen up).not_ge (Nat.succ_le_succ (row.mp yes).1)).elim⟩
  exact ⟨fun _ ↦ ⟨c, pt, recv⟩, fun j yes seen up ↦
    ⟨c, pt, recv.1, next j (row.mp yes).1 (row.mp yes).2 seen up⟩⟩

theorem receipts_of_last (top : Interval.Latest use t.log hi)
    (views : ∀ b s, Query.compromise b s ∈ t.log →
      (mark b = false ∧ Select.Interval.Before t.log (start+1) b s) ∨
      Select.Interval.Delivered t.log (hi.val+1) b s) :
    Receipts (piece mark start hi) t :=
  receipts_of_views fun b s leak ↦ (views b s leak).imp_right fun recv ↦
    ⟨_, top.hit.checkpoint, recv, fun _ _ le _ _ prior ↦
      (t.dag.ranked prior).not_ge (Nat.succ_le_succ le)⟩

theorem piece_eq (u : Option (User m)) (le : lo ≤ hi) :
    piece (fun b ↦ decide (some b ≠ u)) lo.val hi = Select.Interval.mask u lo hi := by
  refine congrArg₂ Mask.mk rfl (funext fun i ↦ ?_)
  change (piece (fun b ↦ decide (some b ≠ u)) lo.val hi).row i =
    (Select.Interval.mask u lo hi).row i
  rw [Bool.eq_iff_iff, row, Select.Interval.row_iff le]
  rfl

theorem windows_of_refresh (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (later : cut ≤ lo.val) (top : Interval.Latest use t.log hi)
    (after : Interval.After use t.log lo)
    (fresh : Interval.Refresh t.dag t.log u lo hi)
    (wallet : Interval.Released t.dag t.log u lo hi) :
    Hit (windows m q) (fun b ↦ decide (some b ≠ u)) cut k use t := by
  refine windows_iff.mpr (.inr ⟨lo, hi, later, top, ?_⟩)
  rw [piece_eq _ (after _ top.hit)]
  exact Interval.valid_of_refresh log safe top after fresh wallet

theorem windows_of_recovery (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (later : cut ≤ lo.val) (top : Interval.Latest use t.log hi)
    (after : Interval.After use t.log lo)
    (r : Select.Interval.Recovery t.dag t.log lo hi x) :
    Hit (windows m q) (fun b ↦ decide (b ≠ x)) cut k use t := by
  have eq : (fun b ↦ decide (b ≠ x)) = (fun b ↦ decide (some b ≠ some x)) := by
    funext b; simp
  rw [eq]
  exact windows_of_refresh log safe later top after (Interval.Refresh.of_recovery r)
    (Interval.Released.of_recovery top.hit.checkpoint r)

def Arrival (q : Nat) (use : Access m) (mark : User m → Bool) (cut : Nat)
    (t : Transcript (User m)) : Prop :=
  ((¬ ∃ i : Slot q, Targets use t.log i) ∧ Receipts (restrict mark cut (Interval.blank m q)) t) ∨
  ∃ lo hi : Slot q, cut ≤ lo.val ∧ Interval.Latest use t.log hi ∧
    Interval.After use t.log lo ∧ Active mark lo.val hi t ∧ Receipts (piece mark lo.val hi) t

theorem Arrival.hit (ok : Arrival q use mark cut t)
    (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log) :
    Hit (windows m q) mark cut k use t := by
  rw [windows_iff]
  rcases ok with ⟨none, receipt⟩ | ⟨l, r, later, top, after, active, receipts⟩
  · exact .inl (clipped_blank.mpr ⟨none, fun b yes ↦ greatest_initial.mpr fun v leak ↦
      (receipt.wallet log safe b v leak).1 yes⟩)
  exact .inr ⟨l, r, later, top, (valid_iff top).mpr ⟨after, active, receipts.wallet log safe⟩⟩

theorem sufficient {X : Type} :
    Auto.Sufficient (fun _ : X ↦ Arrival q use) k (fun _ ↦ windows m q) use :=
  fun _ _ _ _ log safe ok ↦ ok.hit log safe

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Span
