module

public import Proofs.BeeKEM.Security.GeneralWalletMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select

variable {m q k r : Nat} {M : Mask m q} {g : DAG} {qs : List (Query (User m))}
  {i : Slot q} {x : User m} {s : View}

namespace Scan

def walletLimitsAt (M : Mask m q) (qs : List (Query (User m))) (x : User m) (s : View) :
    View :=
  let rows := Finset.univ.filter fun i ↦ M.row i = true ∧ i.val+1 ∈ s ∧ (x,i.val+1) ∈ updates qs
  let limits := rows.image fun i ↦ issuedAfter qs s x (i.val+1)
  if M.initial x then insert (later qs s x (lastAdd qs s x)) limits else limits

theorem mem_walletLimitsAt : r ∈ walletLimitsAt M qs x s ↔
    (M.initial x = true ∧ r = later qs s x (lastAdd qs s x)) ∨
    ∃ i, M.row i = true ∧ i.val+1 ∈ s ∧ Query.update x (i.val+1) ∈ qs ∧
      r = issuedAfter qs s x (i.val+1) := by
  simp only [walletLimitsAt]
  split <;> rename_i marked <;>
    simp only [marked, Finset.mem_insert, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, mem_updates, true_and]
  all_goals
    simp only [and_assoc]
    grind

def walletLimits (M : Mask m q) (qs : List (Query (User m))) : View :=
  (leaks qs).toFinset.biUnion fun z ↦ walletLimitsAt M qs z.1 z.2

theorem mem_walletLimits : r ∈ walletLimits M qs ↔
    ∃ x s, Query.compromise x s ∈ qs ∧ r ∈ walletLimitsAt M qs x s := by
  simp only [walletLimits, Finset.mem_biUnion, Prod.exists, List.mem_toFinset, mem_leaks]

theorem limits_iff : M.OutsideWallet qs k ↔ ∀ r ∈ walletLimits M qs, k ≤ r := by
  constructor
  · intro ok r mem
    obtain ⟨b, v, leaked, used⟩ := mem_walletLimits.mp mem
    rcases mem_walletLimitsAt.mp used with ⟨mark, rfl⟩ | ⟨j, mark, seen, up, rfl⟩
    · exact (ok b v leaked).1 mark
    · exact (ok b v leaked).2 j mark seen up
  · intro enough b v leaked
    exact ⟨fun mark ↦ enough _ (mem_walletLimits.mpr ⟨b, v, leaked,
      mem_walletLimitsAt.mpr (.inl ⟨mark, rfl⟩)⟩), fun j mark seen up ↦
      enough _ (mem_walletLimits.mpr ⟨b, v, leaked,
        mem_walletLimitsAt.mpr (.inr ⟨j, mark, seen, up, rfl⟩)⟩)⟩

theorem limits_min (used : (walletLimits M qs).Nonempty) :
    M.OutsideWallet qs k ↔ k ≤ (walletLimits M qs).min' used := by
  rw [limits_iff]
  exact ⟨fun h ↦ h _ (Finset.min'_mem _ _), fun h _ mem ↦ h.trans (Finset.min'_le _ _ mem)⟩

end Scan

def Mask.UniformWallet (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Prop :=
  ∀ k, BeePred g k qs → M.OutsideWallet qs k

theorem Mask.UniformWallet.unused (unused : ¬ (Scan.walletLimits M qs).Nonempty) :
    M.UniformWallet g qs :=
  fun _ _ ↦ Scan.limits_iff.mpr fun r mem ↦ (unused ⟨r, mem⟩).elim

theorem uniformWallet_iff (used : (Scan.walletLimits M qs).Nonempty) :
    M.UniformWallet g qs ↔ ¬ BeePred g ((Scan.walletLimits M qs).min' used + 1) qs := by
  constructor
  · intro ok safe
    exact (Nat.lt_succ_self _).not_ge ((Scan.limits_min used).mp (ok _ safe))
  · intro upper k safe
    apply (Scan.limits_min used).mpr
    exact le_of_not_gt fun tooLarge ↦ upper (safe.shorten (Nat.succ_pos _) tooLarge)

namespace Scan

def uniformWallet (M : Mask m q) (g : DAG) (qs : List (Query (User m))) : Bool :=
  if used : (walletLimits M qs).Nonempty then
    !(Cost.check g ((walletLimits M qs).min' used + 1) qs).value
  else true

theorem uniformWallet_iff : uniformWallet M g qs = true ↔ M.UniformWallet g qs := by
  rw [uniformWallet]
  split
  · rename_i used
    rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, Cost.check_iff, Select.uniformWallet_iff used]
  · rename_i unused
    exact iff_of_true rfl (Mask.UniformWallet.unused unused)

def uniformClear (g : DAG) (qs : List (Query (User m))) (i : Slot q) : Bool :=
  uniformWallet (rosterLeast g qs i) g qs

theorem uniformClear_iff : uniformClear g qs i = true ↔
    ∀ k, BeePred g k qs → walletClear g qs k i = true := by
  simp only [uniformClear, uniformWallet_iff, Mask.UniformWallet, walletClear, outsideWallet_iff]

end Scan

end Proofs.BeeKEM.Security.Live.Wide.Select
