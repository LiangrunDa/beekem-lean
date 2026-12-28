module

public import Proofs.BeeKEM.Security.PhaseLearningColorBridge

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Neighborhood (Coord value)

variable {α β γ : Type} {m q B k : Nat} {S : Labeling α m q B}
    {a b : α} {part : α → β} {site : Site m q}

inductive Spread (S : Labeling α m q B) (part : α → β) (b : α) : Site m q → Prop
  | target (s : Slot q) (hit : Targets S.use (S.trace b).log s) :
      Spread S part b (S.site b (.inr s))
  | leaf (a : α) (member : part a = part b) (i : Slot q) (x : User m)
      (old : Spread S part b (S.site a (.inr i)))
      (edge : RosterInitial (S.trace a).dag (S.trace a).log i x) :
      Spread S part b (.inl x)
  | row (a : α) (member : part a = part b) (i j : Slot q)
      (old : Spread S part b (S.site a (.inr i)))
      (edge : RosterRow (S.trace a).dag (S.trace a).log i j) :
      Spread S part b (S.site a (.inr j))

theorem Spread.mono {coarse : α → γ} (h : S.Spread part b site)
    (includeAll : ∀ a, part a = part b → coarse a = coarse b) :
    S.Spread coarse b site := by
  induction h with
  | target i hit => exact .target i hit
  | leaf a same i x _ edge ih => exact .leaf a (includeAll a same) i x ih edge
  | row a same i j _ edge ih => exact .row a (includeAll a same) i j ih edge

def mandatory (S : Labeling α m q B) (b : α) : Site m q → Prop
  | .inl x => S.Initial (S.group b) x
  | .inr (i,xs) => S.Demand (S.group b) i xs

theorem Spread.mandatory (h : S.Spread S.group b site) : S.mandatory b site := by
  induction h with
  | target i hit => exact Labeling.Demand.target b i hit
  | leaf a same i x _ edge ih =>
    change S.Demand (S.group b) i (S.view a i) at ih
    rw [← same] at ih
    exact ⟨a,same,i,ih,edge⟩
  | row a same i j _ edge ih =>
    change S.Demand (S.group b) i (S.view a i) at ih
    change S.Demand (S.group b) j (S.view a j)
    rw [← same] at ih ⊢
    exact .earlier a j i ih edge

theorem Demand.source {g : Fin B} {s : Slot q} {xs : List (Query (User m))}
    (hit : S.Demand g s xs) :
    ∃ b, S.group b = g ∧ S.Spread S.group b (.inr (s,xs)) := by
  induction hit with
  | target b i h => exact ⟨b,rfl,.target i h⟩
  | earlier a j i _ edge ih =>
    obtain ⟨b,same,old⟩ := ih
    exact ⟨b,same,.row a same.symm i j old edge⟩

theorem Initial.source {g : Fin B} {x : User m} (hit : S.Initial g x) :
    ∃ b, S.group b = g ∧ S.Spread S.group b (.inl x) := by
  obtain ⟨a,rfl,i,prev,edge⟩ := hit
  obtain ⟨b,same,old⟩ := prev.source
  exact ⟨b,same,.leaf a same.symm i x old edge⟩

theorem source_iff (a : α) (c : Coord m q) :
    value (S.chosen S.smallest a) c = true ↔
      ∃ b, S.group b = S.group a ∧ S.Spread S.group b (S.site a c) := by
  cases c with
  | inl x =>
    refine (S.user_iff a x).trans ⟨Initial.source,?_⟩
    rintro ⟨b,same,h⟩
    rw [← same]
    exact h.mandatory
  | inr i =>
    refine (S.row_iff a i).trans ⟨Demand.source,?_⟩
    rintro ⟨b,same,h⟩
    rw [← same]
    exact h.mandatory

theorem wallet_iff_permitted {v : Transcript (User m)} {M : Mask m q} :
    M.OutsideWallet v.log k ↔ ∀ c, value M c = true → permitted k v c = true := by
  constructor
  · rintro h (x | i) on
    · exact permitted_initial.mpr fun z leak ↦ (h x z leak).1 on
    exact permitted_row.mpr fun x z leak ↦ (h x z leak).2 i on
  intro h x z leak
  exact ⟨fun mark ↦ permitted_initial.mp (h (.inl x) mark) z leak,
    fun i mark ↦ permitted_row.mp (h (.inr i) mark) x z leak⟩

def AllowsFrom (S : Labeling α m q B) (k : Nat) (part : α → β) (a b : α) : Prop :=
  ∀ c, S.Spread part b (S.site a c) → permitted k (S.trace a) c = true

def Allows (S : Labeling α m q B) (k : Nat) (part : α → β) : Prop :=
  ∀ a b, S.group b = S.group a → S.AllowsFrom k part a b

theorem clear_iff_allows : S.Clear k ↔ S.Allows k S.group := by
  constructor
  · intro ok a b same c due
    exact wallet_iff_permitted.mp (ok a) c ((source_iff a c).mpr ⟨b,same,due⟩)
  intro h a
  apply wallet_iff_permitted.mpr
  intro c mark
  obtain ⟨b,same,old⟩ := (source_iff a c).mp mark
  exact h a b same c old

theorem Allows.clear (ok : S.Allows k part)
    (finer : ∀ a b, S.group a = S.group b → part a = part b) : S.Clear k :=
  clear_iff_allows.mpr fun a b same c due ↦ ok a b same c (due.mono (fun y ↦ finer y b))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
