module

public import Proofs.BeeKEM.Security.GeneralWalletRetention
public import Proofs.BeeKEM.Security.GeneralSelectCounted

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {P : Suite} {m q c k : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {i : Slot q} {v : BeeKEM.Sample (User m) P}

def Mask.OutsideWallet (M : Mask m q) (qs : List (Query (User m))) (k : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs →
    (M.initial x = true → k ≤ Scan.later qs s x (Scan.lastAdd qs s x)) ∧
    ∀ i, M.row i = true → i.val+1 ∈ s → Query.update x (i.val+1) ∈ qs →
      k ≤ Scan.issuedAfter qs s x (i.val+1)

def Mask.issuer (M : Mask m q) (x : User m) : Option Nat → Bool
  | none => M.initial x
  | some i => M.row (Repeated.slot q i)

def Mask.Unmarked (M : Mask m q) (v : BeeKEM.Sample (User m) P)
    (qs : List (Query (User m))) (k : Nat) : Prop :=
  ∀ x s, Query.compromise x s ∈ qs → ∀ addr, Archive.Retained v.net s x k addr →
    M.issuer x addr = false

theorem Mask.OutsideWallet.unmarked (ok : M.OutsideWallet qs k)
    (log : Roster.Aligned v g qs) (bound : Origin.Bounded q v)
    (views : ∀ x s, Query.compromise x s ∈ qs → s ⊆ v.seen ∧ v.net.dag.Closed s) :
    M.Unmarked v qs k := by
  intro x s leak addr kept
  obtain ⟨sub, closed⟩ := views x s leak
  obtain ⟨init, rows⟩ := ok x s leak
  apply Bool.eq_false_iff.mpr
  intro mark
  cases addr with
  | none => exact (log.initial sub closed |>.mp kept).not_ge (init mark)
  | some i =>
    obtain ⟨mem, up, small⟩ := (log.rotation sub).mp kept
    have count := rows _ mark
    rw [bound.number (sub mem)] at count
    exact small.not_ge (count mem up)

theorem Mask.Unmarked.outsideWallet (h : M.Unmarked v qs k) (log : Roster.Aligned v g qs)
    (views : ∀ x s, Query.compromise x s ∈ qs → s ⊆ v.seen ∧ v.net.dag.Closed s) :
    M.OutsideWallet qs k := by
  intro x s leak
  obtain ⟨sub, closed⟩ := views x s leak
  constructor
  · intro mark
    apply le_of_not_gt
    intro small
    have free := h x s leak none ((log.initial sub closed).mpr small)
    exact Bool.false_ne_true (free.symm.trans mark)
  · intro j marked mem up
    apply le_of_not_gt
    intro small
    have free := h x s leak _ ((log.rotation sub).mpr ⟨mem, up, small⟩)
    rw [Mask.issuer, slot_number] at free
    exact Bool.false_ne_true (free.symm.trans marked)

theorem outsideWallet_iff (log : Roster.Aligned v g qs) (bound : Origin.Bounded q v)
    (views : ∀ x s, Query.compromise x s ∈ qs → s ⊆ v.seen ∧ v.net.dag.Closed s) :
    M.OutsideWallet qs k ↔ M.Unmarked v qs k :=
  ⟨fun ok ↦ ok.unmarked log bound views, fun h ↦ h.outsideWallet log views⟩

theorem Mask.Timed.outsideWallet (timed : M.Timed g qs k c) (log : Timing.Actual g qs)
    (safe : BeePred g k qs) (asked : Timing.Asked qs c) (update : IsUpdate qs c) :
    M.OutsideWallet qs k := by
  intro x s leak
  constructor
  · intro mark
    rw [Scan.later_eq]
    exact log.gone_count safe asked update leak (timed.1 x mark)
  · intro j mark seen up
    refine le_trans ?_ Scan.later_le
    rw [Scan.later_eq]
    have closed := log.closed x s leak
    have order := log.order x s leak _ seen up
    obtain ⟨a, ctr, challenge⟩ := asked
    rcases timed.2 j mark x s leak seen up with ⟨hc, prior⟩ |
      ⟨early, advance⟩ | last | many
    · exact Archive.count_seen safe challenge update leak closed order hc prior
    · exact Archive.count_advanced safe challenge leak closed order advance early
    · exact (Timing.Witness.of_latest ⟨a, ctr, challenge⟩ seen up last).row_count log safe leak
        seen up last.1
    · exact many

theorem Mask.OutsideWallet.down {T : Mask m q} (ok : M.OutsideWallet qs k)
    (init : ∀ b, T.initial b = true → M.initial b = true)
    (row : ∀ j, T.row j = true → M.row j = true) : T.OutsideWallet qs k :=
  fun x s leak ↦ ⟨fun sel ↦ (ok x s leak).1 (init x sel),
    fun j sel ↦ (ok x s leak).2 j (row j sel)⟩

theorem rosterLeast_wallet (required : M.Rostered g qs) (active : M.row i = true)
    (ok : M.OutsideWallet qs k) : (rosterLeast g qs i).OutsideWallet qs k := by
  obtain ⟨init, row⟩ := rosterLeast_subset required active
  exact ok.down init row

theorem rosterLeast_wallet_iff : (rosterLeast g qs i).OutsideWallet qs k ↔
    ∃ M : Mask m q, M.row i = true ∧ M.Rostered g qs ∧ M.OutsideWallet qs k :=
  ⟨fun ok ↦ ⟨_, rosterLeast_active .., rosterLeast_rostered _ _ _, ok⟩,
    fun ⟨_, active, required, ok⟩ ↦ rosterLeast_wallet required active ok⟩

namespace Scan

def outsideWallet (M : Mask m q) (qs : List (Query (User m))) (k : Nat) : Bool :=
  (leaks qs).all fun z ↦
    decide (M.initial z.1 = true → k ≤ later qs z.2 z.1 (lastAdd qs z.2 z.1)) &&
    (List.finRange (q+1)).all fun j ↦ decide (M.row j = true → j.val+1 ∈ z.2 →
      (z.1,j.val+1) ∈ updates qs → k ≤ issuedAfter qs z.2 z.1 (j.val+1))

theorem outsideWallet_iff : outsideWallet M qs k = true ↔ M.OutsideWallet qs k := by
  simp only [outsideWallet, List.all_eq_true, Prod.forall, mem_leaks, Bool.and_eq_true,
    decide_eq_true_eq, List.mem_finRange, true_implies, mem_updates, Mask.OutsideWallet]

def walletRule (k : Nat) : Rule m q :=
  fun _ M g qs ↦ rostered M g qs && outsideWallet M qs k

theorem walletRule_iff :
    walletRule k i M g qs = true ↔ M.Rostered g qs ∧ M.OutsideWallet qs k := by
  rw [walletRule, Bool.and_eq_true, rostered_iff, outsideWallet_iff]

def walletClear (g : DAG) (qs : List (Query (User m))) (k : Nat) (i : Slot q) : Bool :=
  outsideWallet (rosterLeast g qs i) qs k

theorem walletClear_iff : walletClear g qs k i = true ↔
    ∃ M : Mask m q, M.row i = true ∧ M.Rostered g qs ∧ M.OutsideWallet qs k := by
  rw [walletClear, outsideWallet_iff, rosterLeast_wallet_iff]

end Scan
end Proofs.BeeKEM.Security.Live.Wide.Select
