module

public import Proofs.BeeKEM.Security.PhaseLearningColorCoord

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {α : Type} {m q B k : Nat} {S : Labeling α m q B}
    {a : α} {i : Fin B} {s : Slot q} {xs : List (Query (User m))} {x : User m}

def HasLeaf (S : Labeling α m q B) (i : Fin B) (x : User m) : Prop :=
  ∃ b, S.group b = i ∧ (S.need b).initial x = true

def HasRow (S : Labeling α m q B) (i : Fin B) (s : Slot q) (xs : List (Query (User m))) :
    Prop := ∃ b, S.group b = i ∧ S.view b s = xs ∧ (S.need b).row s = true

def Bridged (S : Labeling α m q B) : Prop :=
  ∀ a b, S.group b = S.group a → ∀ s, (S.need b).row s = true → S.view b s = S.view a s →
    (∀ x, RosterInitial (S.trace a).dag (S.trace a).log s x → S.HasLeaf (S.group a) x) ∧
    ∀ j, RosterRow (S.trace a).dag (S.trace a).log s j →
      S.HasRow (S.group a) j (S.view a j)

theorem Coherent.bridged (ok : S.Coherent) : S.Bridged := by
  intro a b same s need view
  obtain ⟨leaf,row⟩ := ok a b same.symm s need view.symm
  obtain ⟨must,prior⟩ := Common.least_rostered q S.use (S.trace b) s need
  refine ⟨fun x edge ↦ ⟨b,same,must x (leaf x edge)⟩,?_⟩
  intro j edge
  obtain ⟨past,eq⟩ := row j edge
  exact ⟨b,same,eq.symm,prior j past⟩

theorem Bridged.demand_iff (ok : S.Bridged) :
    S.Demand i s xs ↔ S.HasRow i s xs := by
  constructor
  · intro bit
    induction bit with
    | target a j hit => exact ⟨a,rfl,rfl,Common.least_target hit⟩
    | earlier a j l _ edge ih =>
      obtain ⟨b,same,view,yes⟩ := ih
      exact (ok a b same l yes view).2 j edge
  rintro ⟨b,rfl,rfl,yes⟩
  exact own_row b yes

theorem Bridged.initial_iff (ok : S.Bridged) :
    S.Initial i x ↔ S.HasLeaf i x := by
  constructor
  · rintro ⟨a,rfl,j,due,edge⟩
    obtain ⟨b,same,view,yes⟩ := ok.demand_iff.mp due
    exact (ok a b same j yes view).1 x edge
  rintro ⟨b,rfl,yes⟩
  exact own_initial b yes

theorem bridged_iff :
    S.Bridged ↔ (∀ i x, S.Initial i x → S.HasLeaf i x) ∧
      ∀ i s xs, S.Demand i s xs → S.HasRow i s xs := by
  refine ⟨fun ok ↦ ⟨fun _ _ ↦ ok.initial_iff.mp,fun _ _ _ ↦ ok.demand_iff.mp⟩,?_⟩
  rintro ⟨leaf,row⟩ a b same j yes view
  have old : S.Demand (S.group a) j (S.view a j) := by
    rw [← same,← view]
    exact own_row b yes
  exact ⟨fun x e ↦ leaf _ _ ⟨a,rfl,j,old,e⟩,fun s e ↦ row _ _ _ (.earlier a s j old e)⟩

theorem Bridged.clear_iff (ok : S.Bridged) : S.Clear k ↔ S.WalletPairs k := by
  refine ⟨Clear.wallets,?_⟩
  intro pair a x z leak
  constructor
  · intro mark
    obtain ⟨b,same,yes⟩ := ok.initial_iff.mp ((S.user_iff a x).mp mark)
    exact (pair a b same x z leak).1 yes
  intro j mark
  obtain ⟨b,same,view,yes⟩ := ok.demand_iff.mp ((S.row_iff a j).mp mark)
  exact (pair a b same x z leak).2 j yes view

theorem Bridged.proper_iff (ok : S.Bridged) :
    (∃ D, S.Covers D k) ↔ S.Individual k ∧ S.Proper k :=
  Labeling.clear_iff.symm.trans (ok.clear_iff.trans wallet_pairs_iff)

theorem Bridged.two_iff (ok : S.Bridged) : S.Clear k ↔
    ∀ a b, S.group b = S.group a → (S.sample (two a b)).check k = true := by
  constructor
  · exact fun h a b _ ↦ ((S.sample _).check_iff _).mpr (h.sample _)
  intro pairs
  refine (ok.clear_iff).mpr ?_
  intro a b same
  exact (((S.sample _).check_iff k).mp (pairs a b same)).wallets 0 1 same

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
