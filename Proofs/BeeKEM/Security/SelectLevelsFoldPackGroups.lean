module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPack

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

open Levels.Online.Adaptive.Ordinal (Guess Chart)
open TracePlan (Ordered InitialClear ExtraClear roster)

open Adaptive.Greedy (Repeats)
open Adaptive.Ordinal (seed loss costAt)

namespace Pack

variable {d : Target.Selectors m q} {p : PublicEvent m} {r a : Nat}

theorem current
    (clean : ∀ z k t, relevant d p z k t → Ordered (d z).2.2.1 t ∧ InitialClear k (d z).2.2.1 t)
    (pair : ∀ z k, Repeats (L z) (relevant d p z k)
      (fun x t ↦ Policy.Affordable (Schedule.width k (d z).2.2.1 t)
        (costAt k (d z).2.2.1 x t) r (z^a+1))) : Pack d p L r a := by
  constructor
  · intro z k t good
    obtain ⟨order,ini⟩ := clean z k t good
    exact (good.2.2.1.ordered_full good.2.2.2.2 order).mpr ini
  intro z k xs all
  obtain ⟨u,v,lt,cheap⟩ := pair z k xs all
  have ⟨_,_,run,_,hit⟩ := all u
  have ⟨_,_,now,_,ok⟩ := all v
  have prior := (clean z k _ (all u)).1
  have order := (clean z k _ (all v)).1
  refine ⟨u,v,lt,?_⟩
  dsimp only
  rw [Adaptive.Ordinal.ordered_loss run hit prior now ok order,Cuts.total,Cuts.initial,
    Cuts.old,now.ordered_roster ok.2.2 order]
  exact cheap

theorem groups {α : Type} {n : Nat} {eligible : α → Prop} {R : α → α → Prop}
    (tag : α → Fin n → Prop)
    (exists_tag : ∀ x, eligible x → ∃ w, tag x w)
    (fits : ∀ x y w, eligible x → eligible y → tag x w → tag y w → R x y) :
    Repeats n eligible R := by
  intro xs all
  choose f ht using fun i ↦ exists_tag _ (all i)
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt f
    (by simp only [Fintype.card_fin,Nat.lt_succ_self])
  rcases ne.lt_or_gt with lt|lt
  · exact ⟨i,j,lt,fits _ _ _ (all i) (all j) (ht i) (eq.symm ▸ ht j)⟩
  exact ⟨j,i,lt,fits _ _ _ (all j) (all i) (ht j) (eq ▸ ht i)⟩

theorem grouped
    (clean : ∀ z k t, relevant d p z k t → Ordered (d z).2.2.1 t ∧ InitialClear k (d z).2.2.1 t)
    (tag : ∀ z, Nat → Transcript (User (m z)) → Fin (L z) → Prop)
    (all : ∀ z k t, relevant d p z k t → ∃ w, tag z k t w)
    (fits : ∀ z k x t w, relevant d p z k x → relevant d p z k t →
      tag z k x w → tag z k t w →
      Policy.Affordable (Schedule.width k (d z).2.2.1 t)
        (costAt k (d z).2.2.1 x t) r (z^a+1)) : Pack d p L r a :=
  current clean fun z k ↦ groups (tag z k) (all z k) (fits z k)

end Pack

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
