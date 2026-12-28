module

public import Proofs.BeeKEM.Security.PhaseCostCap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open IdealSecret

variable {U Ω : Type} {P : Suite} {n q : Nat}

theorem take_cap {α : Type} (k : Nat) {xs : List α} (le : xs.length ≤ q+1) :
    xs.take k = xs.take (cap q k) := by
  rw [cap,← List.take_take,List.take_of_length_le le]

variable [DecidableEq U]

theorem archive_cap (N : Network U P) (k : Nat) (x : U) {s : View}
    (le : s.card ≤ q) : N.archive s x (.last k) = N.archive s x (.last (cap q k)) := by
  have len : ((N.issued s x).sort (· ≥ ·)).length ≤ q+1 := by
    rw [Finset.length_sort]
    exact (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
      (Nat.add_le_add_right (Finset.card_image_le.trans le) 1))
  simp only [Network.archive,Retention.keep,take_cap k len]

theorem wallet_cap (N : Network U P) (K : Keys P) (k : Nat) (x : U) {s : View}
    (le : s.card ≤ q) :
    N.wallet K s x (.last k) = N.wallet K s x (.last (cap q k)) := by
  rw [Network.wallet,Network.wallet,archive_cap _ k _ le]

theorem inbox_size {g : Group U P} (x : U) (room : g.rank ≤ q) :
    (g.inbox x).card ≤ q := by
  have sub : g.inbox x ⊆ Finset.range q :=
    fun _ h ↦ Finset.mem_range.mpr ((g.before (g.sub x h)).trans_le room)
  exact (Finset.card_le_card sub).trans_eq (Finset.card_range _)

theorem mismatch_cap (k : Nat) (x : U) (i : Nat) (e : P.SK ↪ Bits n)
    {g : Group U P} (room : g.rank ≤ q) :
    g.mismatch x i k e = g.mismatch x i (cap q k) e := by
  have len := inbox_size x room
  simp only [Group.mismatch,Group.decrypt,Group.expected,
    wallet_cap _ _ k _ len,archive_cap _ k _ len]
  rfl

variable (D : Data U Ω P n) (k : Nat)

omit [DecidableEq U] in
theorem pending_cap (ω : Ω) (x : U) :
    D.pending ω k x = D.pending ω (cap q k) x :=
  take_cap k (Nat.succ_pos q)

theorem personal_cap {s : State U Ω P} (room : s.rank ≤ q) (x : U) :
    D.personalKeys s k x = D.personalKeys s (cap q k) x := by
  rcases s with ⟨ω,_ | g⟩
  · exact pending_cap _ _ _ _
  · simp only [Data.personalKeys,pending_cap (q := q) D k,
      wallet_cap _ _ k _ (inbox_size (g := g) x room)]

theorem snapshot_cap {s : State U Ω P} (room : s.rank ≤ q) (x : U) :
    D.snapshot s k x = D.snapshot s (cap q k) x := by
  rw [Data.snapshot,Data.snapshot,personal_cap D k room]

theorem delivery_cap (ω : Ω) {g : Group U P} (room : g.rank ≤ q)
    (u : U) (c : Nat) (x : U) :
    (D.deliver ω g k u c x).answer = (D.deliver ω g (cap q k) u c x).answer := by
  unfold Data.deliver
  split
  · rfl
  · rename_i i idx
    split
    · have ok : (g.receive x i (Group.index_sound idx).1).rank ≤ q := room
      simp only [mismatch_cap k x i D.encode ok]
    · rfl

theorem transition_cap {s : State U Ω P} (room : s.rank ≤ q) (r : Request U) :
    (D.transition k s r).answer = (D.transition (cap q k) s r).answer := by
  cases r with
  | compromise u =>
    rw [Data.transition,Data.transition,snapshot_cap _ _ room]
  | deliver u c x =>
    rcases s with ⟨ω,_ | g⟩
    · rfl
    · exact delivery_cap D k ω (g := g) room u c x
  | create _ xs => rcases s with ⟨_,_ | _⟩ <;> cases xs <;> rfl
  | _ => rcases s with ⟨_,_ | _⟩ <;> rfl

end Proofs.BeeKEM.Security.Live.Phase
