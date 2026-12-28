module

public import Proofs.BeeKEM.Security.PhaseLearningColorGraph
public import Proofs.BeeKEM.Security.NeighborhoodMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling

open Neighborhood (Coord value)

abbrev Site (m q : Nat) := User m ⊕ Slot q × List (Query (User m))

variable {α : Type} {m q B k d : Nat} {S : Labeling α m q B}
    {a b : α} {v : Transcript (User m)} {x : User m} {j : Slot q}

def siteOf (cut : Slice m q) (v : Transcript (User m)) : Coord m q → Site m q
  | .inl x => .inl x
  | .inr j => .inr (j,cut j v.log)

def site (S : Labeling α m q B) (a : α) : Coord m q → Site m q :=
  siteOf S.cut (S.trace a)

def must (S : Labeling α m q B) (a : α) : Coord m q → Bool := value (S.need a)

def permitted (k : Nat) (v : Transcript (User m)) : Coord m q → Bool
  | .inl x => (Scan.leaks v.log).all fun z ↦
      decide (z.1 = x → k ≤ Scan.later v.log z.2 x (Scan.lastAdd v.log z.2 x))
  | .inr j => (Scan.leaks v.log).all fun z ↦
      decide (j.val+1 ∈ z.2 → (z.1,j.val+1) ∈ Scan.updates v.log →
        k ≤ Scan.issuedAfter v.log z.2 z.1 (j.val+1))

theorem permitted_initial :
    permitted (q := q) k v (.inl x) = true ↔ ∀ z, Query.compromise x z ∈ v.log →
      k ≤ Scan.later v.log z x (Scan.lastAdd v.log z x) := by
  simp only [permitted,List.all_eq_true,Prod.forall,Scan.mem_leaks,decide_eq_true_eq]
  refine ⟨fun h z leak ↦ h _ _ leak rfl,?_⟩
  rintro h y z leak rfl
  exact h _ leak

theorem permitted_row :
    permitted k v (.inr j) = true ↔ ∀ x z, Query.compromise x z ∈ v.log →
      j.val+1 ∈ z → Query.update x (j.val+1) ∈ v.log →
        k ≤ Scan.issuedAfter v.log z x (j.val+1) := by
  simp only [permitted,List.all_eq_true,Prod.forall,Scan.mem_leaks,Scan.mem_updates,
    decide_eq_true_eq]

theorem compatibleWith_iff :
    S.CompatibleWith k a b ↔ ∀ c, S.must b c = true → S.site b c = S.site a c →
      permitted k (S.trace a) c = true := by
  constructor
  · intro ok c need same
    cases c with
    | inl x => exact permitted_initial.mpr fun z leak ↦ (ok x z leak).1 need
    | inr j =>
      have eq : S.view b j = S.view a j := (Prod.mk.inj (Sum.inr.inj same)).2
      exact permitted_row.mpr fun x z leak ↦ (ok x z leak).2 j need eq
  intro fits x z leak
  exact ⟨fun need ↦ permitted_initial.mp (fits (.inl x) need rfl) _ leak,
    fun j need same ↦ permitted_row.mp (fits (.inr j) need
      (congrArg (fun xs ↦ Sum.inr (j,xs)) same)) x z leak⟩

theorem individual_iff :
    S.Individual k ↔ ∀ a c, S.must a c = true → permitted k (S.trace a) c = true := by
  constructor
  · exact fun ok a c h ↦ compatibleWith_iff.mp ((self_iff a).mpr (ok a)) c h rfl
  exact fun ok a ↦ (self_iff a).mp (compatibleWith_iff.mpr fun c h _ ↦ ok a c h)

def Between (S : Labeling α m q B) (k : Nat) (guess : α → Coord m q → Bool) : Prop :=
  ∀ a c, (S.must a c = true → guess a c = true) ∧
    (guess a c = true → permitted k (S.trace a) c = true)

theorem Between.pairs {guess : α → Coord m q → Bool} (ok : S.Between k guess)
    (shared : ∀ a b, S.group b = S.group a → ∀ c, S.site b c = S.site a c →
      guess b c = guess a c) : S.WalletPairs k := by
  intro a b same
  apply compatibleWith_iff.mpr
  intro c on eq
  exact (ok a c).2 ((shared a b same c eq) ▸ (ok b c).1 on)

theorem Between.recolor {guess : α → Coord m q → Bool} (ok : S.Between k guess)
    (group : α → Fin d)
    (shared : ∀ a b, group b = group a → ∀ c, S.site b c = S.site a c →
      guess b c = guess a c) : (S.recolor group).WalletPairs k :=
  Between.pairs (S := S.recolor group) (guess := guess) ok shared

theorem ConsistentCut.by_labels (h : S.ConsistentCut) (group : α → Fin d)
    (label : Fin d → Site m q → Bool)
    (ok : S.Between k (fun a c ↦ label (group a) (S.site a c))) :
    (S.recolor group).Clear k :=
  (ok.recolor group (fun _ _ eq _ same ↦ congrArg₂ label eq same)).clear (h.recolor group)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Labeling
