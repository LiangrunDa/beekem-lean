module

public import Proofs.BeeKEMVariants.D1.Tables.MaintainedCausal
public import Proofs.BeeKEMVariants.D1.Index.Range

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Maintained

def arrived (n : ℕ) (x : Fin M) := D1Paid.received (tr.base n).state x

theorem arrived_card (le : n ≤ Q) (x : Fin M) :
    (arrived tr n x).card = ((tr.base n).state.hist.inbox x).card := by
  apply Finset.card_image_of_injOn
  intro i hi j hj eq
  exact Head.LocalName.address_injective (tr.sound n le).valid
    ((tr.base n).state.hist.sub _ hi) ((tr.base n).state.hist.sub _ hj) eq

theorem seen_bound (le : n ≤ Q) : (tr.base n).state.hist.seen.card ≤ n := by
  apply (tr.sound n le).valid.bound.trans
  induction n with
  | zero =>
    rw [← Home.ledger_eq tr 0 le]
    exact Nat.le_refl 0
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    change (tr.base (b.val+1)).state.log.length ≤ b.val+1
    rw [Home.state_step]
    have prev := ih b.isLt.le
    change (tr.base b.val).state.log.length ≤ b.val at prev
    rw [← tr.old b] at prev
    cases tr.cmd b with
    | inl => exact prev.trans b.val.le_succ
    | inr r =>
      change (Ledger.step (tr.idx b).state r).log.length ≤ b.val+1
      rw [Ledger.log_length]
      exact Nat.succ_le_succ prev

theorem peak_bound (le : n ≤ Q) (x : Fin M) :
    peak tr n x ≤ ((tr.base n).state.hist.inbox x).card := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    let b : Fin Q := ⟨n,le⟩
    rw [peak_step tr b x]
    exact max_le ((ih b.isLt.le).trans
      (Finset.card_le_card ((Home.progress tr n.le_succ le).hist.inbox x)))
      (Finset.card_le_card (Roster.roster_sub _ _))

def station (n : ℕ) (x : Fin M) := (online tr n).sites x

def indexWidth (m : ℕ) := max 3 (Nat.clog 2 (6*m))

theorem index_width (m : ℕ) : Range.Program.Capacity m (indexWidth m) :=
  ⟨(Nat.le_pow_clog (by decide : 1 < 2) (6*m)).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _)),le_max_left _ _⟩

structure Hot (z : Site M) (events : ℕ) : Prop where
  capacity : z.capacity ≤ events
  pool : D1Pool.Valid z.store.pool z.store.tree.root.size
  index : z.source.index.n ≤ events
  packed : ∃ image : Range.Program.Packed z.source.index.n (indexWidth z.source.index.n),
    image.decode = z.source.index

theorem hot_at (le : n ≤ Q) (x : Fin M) :
    Hot (station tr n x) (arrived tr n x).card ∧ (arrived tr n x).card ≤ n := by
  rw [arrived_card tr le]
  have cur := (prefix_at tr n le).current
  have src := cur.sites x
  unfold station
  refine ⟨⟨(cur.peak x).le.trans (peak_bound tr le x),?_,?_,
    (Range.Program.resident src.index.built).pack _ (index_width _)⟩,
    (Finset.card_le_card ((tr.base n).state.hist.sub _)).trans (seen_bound tr le)⟩
  · have pool := src.ready.pool.past.exact.1
    rw [HotRoster.length_rows] at pool
    rw [src.ready.pool.tree.count]
    exact pool
  rw [src.index.count]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end BeeKEMVariants.Dynamic.Space
