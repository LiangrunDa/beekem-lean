module

public import Proofs.BeeKEM.Security.CommonPackLabelSupport
public import Proofs.BeeKEM.Security.CommonIntervalLeast

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

variable {α β : Type} {m q B k : Nat} {S : Labeling α m q B}
    {a b : α} {i : Fin B} {s : Slot q} {xs : List (Query (User m))} {u : User m}

def need (S : Labeling α m q B) (a : α) := Common.least q S.use (S.trace a)

def Coherent (S : Labeling α m q B) : Prop :=
  ∀ a b, S.group a = S.group b → ∀ s, (S.need b).row s = true → S.view a s = S.view b s →
    (∀ x, RosterInitial (S.trace a).dag (S.trace a).log s x →
      RosterInitial (S.trace b).dag (S.trace b).log s x) ∧
    ∀ j, RosterRow (S.trace a).dag (S.trace a).log s j →
      RosterRow (S.trace b).dag (S.trace b).log s j ∧ S.view a j = S.view b j

theorem Coherent.sample (ok : S.Coherent) (f : β → α) : (S.sample f).Coherent :=
  fun a b ↦ ok (f a) (f b)

theorem own_row (a : α) (hit : (S.need a).row s = true) :
    S.Demand (S.group a) s (S.view a s) :=
  (S.row_iff a s).mp ((Common.least_minimal (S.closed_smallest a).2
    (S.closed_smallest a).1).2 s hit)

theorem own_initial (a : α) (hit : (S.need a).initial u = true) :
    S.Initial (S.group a) u :=
  (S.user_iff a u).mp ((Common.least_minimal (S.closed_smallest a).2
    (S.closed_smallest a).1).1 u hit)

theorem Coherent.demand_iff (ok : S.Coherent) :
    S.Demand i s xs ↔
      ∃ a, S.group a = i ∧ S.view a s = xs ∧ (S.need a).row s = true := by
  constructor
  · intro hit
    induction hit with
    | target a s seed => exact ⟨a,rfl,rfl,Common.least_target seed⟩
    | earlier a s j _ edge ih =>
      obtain ⟨b,group,view,on⟩ := ih
      obtain ⟨earlier,eq⟩ := (ok a b group.symm j on view.symm).2 s edge
      exact ⟨b,group,eq.symm,(Common.least_rostered q S.use (S.trace b) j on).2 s earlier⟩
  rintro ⟨a,rfl,rfl,hit⟩
  exact own_row a hit

theorem Coherent.initial_iff (ok : S.Coherent) :
    S.Initial i u ↔ ∃ a, S.group a = i ∧ (S.need a).initial u = true := by
  constructor
  · rintro ⟨a,rfl,j,due,edge⟩
    obtain ⟨b,group,view,on⟩ := ok.demand_iff.mp due
    exact ⟨b,group,(Common.least_rostered q S.use (S.trace b) j on).1 u
      ((ok a b group.symm j on view.symm).1 u edge)⟩
  rintro ⟨a,rfl,yes⟩
  exact own_initial a yes

theorem Coherent.chosen_row (ok : S.Coherent) :
    (S.chosen S.smallest a).row s = true ↔
      ∃ b, S.group b = S.group a ∧ S.view b s = S.view a s ∧ (S.need b).row s = true :=
  (S.row_iff a s).trans ok.demand_iff

theorem Coherent.chosen_initial (ok : S.Coherent) :
    (S.chosen S.smallest a).initial u = true ↔
      ∃ b, S.group b = S.group a ∧ (S.need b).initial u = true :=
  (S.user_iff a u).trans ok.initial_iff

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
