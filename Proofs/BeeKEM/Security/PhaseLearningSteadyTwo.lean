module

public import Proofs.BeeKEM.Security.PhaseLearningSteadyLabels

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {α : Type} {m q B k d : Nat} {S : Labeling α m q B}
    {a b : α} {D : Online m q B}

def CompatibleWith (S : Labeling α m q B) (k : Nat) (a b : α) : Prop :=
  ∀ x z, Query.compromise x z ∈ (S.trace a).log →
    ((S.need b).initial x = true →
      k ≤ Scan.later (S.trace a).log z x (Scan.lastAdd (S.trace a).log z x)) ∧
    ∀ j, (S.need b).row j = true → S.view b j = S.view a j →
      j.val+1 ∈ z → Query.update x (j.val+1) ∈ (S.trace a).log →
      k ≤ Scan.issuedAfter (S.trace a).log z x (j.val+1)

def WalletPairs (S : Labeling α m q B) (k : Nat) : Prop :=
  ∀ a b, S.group b = S.group a → S.CompatibleWith k a b

theorem Clear.wallets (ok : S.Clear k) : S.WalletPairs k := by
  intro a b group x z leak
  obtain ⟨leaf,row⟩ := ok a x z leak
  constructor
  · intro on
    apply leaf
    rw [S.user_iff,← group]
    exact own_initial b on
  intro j on same
  apply row
  rw [S.row_iff,← group,← same]
  exact own_row b on

theorem Covers.wallets (ok : S.Covers D k) : S.WalletPairs k := ok.clear.wallets

theorem WalletPairs.clear (ok : S.WalletPairs k) (aligned : S.Coherent) : S.Clear k := by
  intro a x z leak
  constructor
  · intro on
    obtain ⟨b,group,yes⟩ := aligned.chosen_initial.mp on
    exact (ok a b group x z leak).1 yes
  intro j on
  obtain ⟨b,group,same,yes⟩ := aligned.chosen_row.mp on
  exact (ok a b group x z leak).2 j yes same

theorem WalletPairs.covers (ok : S.WalletPairs k) (aligned : S.Coherent) :
    S.Covers S.smallest k := (ok.clear aligned).covers

theorem Coherent.clear_iff (ok : S.Coherent) : S.Clear k ↔ S.WalletPairs k :=
  ⟨Clear.wallets,fun h ↦ h.clear ok⟩

theorem Coherent.covers_iff (ok : S.Coherent) :
    (∃ D, S.Covers D k) ↔ S.WalletPairs k :=
  Labeling.clear_iff.symm.trans ok.clear_iff

def two (a b : α) : Fin 2 → α := fun i ↦ if i = 0 then a else b

theorem Coherent.two_iff (ok : S.Coherent) : S.Clear k ↔
    ∀ a b, S.group b = S.group a → (S.sample (two a b)).check k = true := by
  constructor
  · exact fun h a b _ ↦ ((S.sample _).check_iff _).mpr (h.sample _)
  intro pairs
  refine (ok.clear_iff).mpr ?_
  intro a b group
  have good := ((S.sample _).check_iff k).mp (pairs a b group)
  exact good.wallets 0 1 group

theorem Coherent.check_iff {T : Labeling (Fin d) m q B} (ok : T.Coherent) :
    T.check k = true ↔ T.WalletPairs k :=
  (T.check_iff k).trans ok.clear_iff

theorem Coherent.trained_iff {T : Labeling (Fin d) m q B} (ok : T.Coherent) :
    T.Covers T.train.online k ↔ T.WalletPairs k := by
  rw [T.train_eq]
  exact ⟨Covers.wallets,fun h ↦ h.covers ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
