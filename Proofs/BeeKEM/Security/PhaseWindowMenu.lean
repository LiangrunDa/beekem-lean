module

public import Proofs.BeeKEM.Security.PhaseWindowSingle
public import Proofs.BeeKEM.Security.GeneralWalletMenu
public import Proofs.BeeKEM.Security.CommonIntervalMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open Wide Wide.Select
variable {m q k L M lo hi : Nat} {t : Transcript (User m)} {R : Mask m q}
  {use : Common.Access m}

abbrev singleWidth (q L : Nat) := L * (q+1) + 1

theorem singleWidth_poly {q L : Nat → Nat} (pq : PolyBound q) (pl : PolyBound L) :
    PolyBound (fun z ↦ singleWidth (q z) (L z)) :=
  (pl.mul (pq.add (PolyBound.const 1))).add (PolyBound.const 1)

variable (C : Select.Menu m q L)

def singleMenu : Common.Menu m q (singleWidth q L) where
  mask := Fin.cases (Common.Interval.blank m q) fun j ↦
    let pair : Fin L × Wide.Slot q := finProdFinEquiv.symm j
    C.mask pair.2 pair.1
  fallback := 0

theorem singleMenu_entry (i : Wide.Slot q) (r : Fin L) :
    (singleMenu C).mask (finProdFinEquiv (r,i)).succ = C.mask i r := by
  simp only [singleMenu,Fin.cases_succ,Equiv.symm_apply_apply]

theorem singleMenu_zero : usable k t ((singleMenu C).mask 0) := by
  change usable k t (Common.Interval.blank m q)
  simp [usable, Common.Interval.blank, Mask.Rostered, Mask.OutsideWallet]

def PerTarget (use : Common.Access m) (k : Nat) (t : Transcript (User m)) : Prop :=
  ∀ i : Wide.Slot q, Common.Targets use t.log i → C.CoversWallet k i t

theorem separate_menu (ok : PerTarget C use k t) : Separate (singleMenu C) use k t := by
  intro i hit
  obtain ⟨r,entry⟩ := ok i hit
  refine ⟨(finProdFinEquiv (r,i)).succ,?_⟩
  rw [singleMenu_entry]
  exact ⟨C.active i r,entry⟩

theorem chosen_menu (short : hi-lo ≤ 1) (ok : PerTarget C use k t) :
    (singleMenu C).chosen k use (clip lo hi t) = true :=
  single_chosen _ short ⟨0,singleMenu_zero C⟩ (separate_menu C ok)

theorem perTarget_of_roster (log : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (ok : ∀ i : Wide.Slot q, Common.Targets use t.log i → C.CoversRoster k i t) :
    PerTarget C use k t := by
  intro i hit
  obtain ⟨a,c,_,ask⟩ := hit.1
  exact C.coversWallet_of_roster (ok i hit) log safe ⟨a,c,ask⟩ hit.2

theorem perTarget_of_clear (ok : ∀ i : Wide.Slot q, Common.Targets use t.log i →
    (∃ r, C.mask i r = rosterLeast t.dag t.log i) ∧ Scan.walletClear t.dag t.log k i = true) :
    PerTarget C use k t := by
  intro i hit
  exact (C.wallet_iff_clear (ok i hit).1).mpr (ok i hit).2

theorem singleMenu_interval :
    singleMenu (Select.Interval.menu m q) = Common.Interval.menu m q := rfl

end Proofs.BeeKEM.Security.Live.Phase
