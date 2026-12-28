module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsShape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense)
open LayerCuts (sampleSet)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {d r k B : Nat} {c : Seed m q h}

variable {α : Type} {F : α → Seed m q h}

noncomputable def representative (s : Shape m q d) : Seed m q d := by
  classical
  exact if yes : ∃ c, shape c = s then yes.choose else default

theorem recover (c : Seed m q d) : ∃ g, act g (representative (shape c)) = c := by
  apply shape_iff.mp
  have yes : ∃ v, shape v = shape c := ⟨c,rfl⟩
  simp only [representative,dite_eq_left yes,yes.choose_spec]

def symmetric (F : α → Seed m q h) :=
  ∀ g : Group m q, ∃ f : α → α, Function.Injective f ∧ ∀ u, F (f u) = act g (F u)

def limited (d : Nat) (c : Seed m q h) : Seed m q d :=
  (c.1,fun j ↦ ⟨min (c.2 j).val d,Nat.lt_succ_of_le (min_le_right _ _)⟩)

def symAt (d : Nat) (F : α → Seed m q h) := symmetric (limited d ∘ F)

theorem symmetric.symAt_of (sym : symmetric F) (d : Nat) : symAt d F := by
  intro g
  obtain ⟨f,inj,eq⟩ := sym g
  exact ⟨f,inj,fun u ↦ congrArg (limited d) (eq u)⟩

theorem limited_self (c : Seed m q h) : limited h c = c :=
  Prod.ext rfl (funext fun j ↦ Fin.ext (min_eq_left (Nat.le_of_lt_succ (c.2 j).isLt)))

theorem symAt_self : symAt h F ↔ symmetric F := by
  simp only [symAt,Function.comp_def,limited_self]

theorem symAt_of_le {e : Nat} (sym : symAt d F) (le : e ≤ d) : symAt e F := by
  have same : limited e ∘ limited d ∘ F = limited e ∘ F := by
    funext u
    exact Prod.ext rfl (funext fun j ↦ Fin.ext (by simp [limited,min_assoc,min_eq_right le]))
  change symmetric (limited e ∘ F)
  rw [← same]
  exact symmetric.symAt_of sym e

section

variable {β : Type} [Fintype α] [Fintype β]

theorem some_row [Nonempty α] (A : α → Finset β) (C : β → Finset α)
    (mem : ∀ a b, a ∈ C b ↔ b ∈ A a) (many : ∀ b, Fintype.card α ≤ B * (C b).card) :
    ∃ a, Fintype.card β ≤ B * (A a).card := by
  classical
  by_contra! few
  have same : ∑ b, (C b).card = ∑ a, (A a).card := by
    calc
      _ = ∑ b, ∑ a, if a ∈ C b then (1 : Nat) else 0 := by simp
      _ = _ := by rw [sum_comm]; simp [mem]
  have low := sum_le_sum (s := univ) (fun b _ ↦ many b)
  have high := sum_lt_sum_of_nonempty univ_nonempty (fun a _ ↦ few a)
  rw [← mul_sum,same,mul_sum] at low
  have impossible := low.trans_lt high
  simp only [sum_const,card_univ,smul_eq_mul,mul_comm (Fintype.card β),lt_self_iff_false] at impossible

end

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms
