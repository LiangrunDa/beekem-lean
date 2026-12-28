module

public import Proofs.BeeKEM.Security.SelectLevelsProfileOptimal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open IdealSecret SingleChallenge

variable {m q h n k d l : Nat} {i j : Slot q} {c : Address m q h} {M N : Profile m q}

namespace Evidence

variable {E : Evidence m q h}

theorem preserve (E : Evidence m q h) (i : Slot q) :
    Stronger h n (E.put i E.optimal) E.optimal := by
  refine ⟨fun _ ↦ id,?_⟩
  intro j _
  by_cases eq : j = i
  · subst j
    have hle := le_limit (E.optimal_valid.2 i) (E.optimal_le i)
    simpa only [put,Function.update_self,min_eq_left (E.optimal_le i)] using hle
  simp only [put,Function.update_of_ne eq]
  exact min_le_left _ _

theorem raise_valid (E : Evidence m q h) (i : Slot q) :
    E.Valid (E.put i E.optimal) := by
  refine ⟨E.optimal_valid.1,?_⟩
  intro j
  by_cases eq : j = i
  · subst j
    have high : (E.put i E.optimal).keep i = E.limit i E.optimal := Function.update_self ..
    rw [high]
    exact (E.limit_ok i _).2.mono le_rfl (E.preserve i) le_rfl
  have other : (E.put i E.optimal).keep j = E.optimal.keep j := Function.update_of_ne eq _ _
  rw [other]
  exact (E.optimal_valid.2 j).mono le_rfl (E.preserve i) le_rfl

theorem optimal_eq (E : Evidence m q h) (i : Slot q) :
    E.optimal.keep i = E.limit i E.optimal := by
  refine le_antisymm (le_limit (E.optimal_valid.2 i) (E.optimal_le i)) ?_
  have hle := (E.raise_valid i).le_optimal i
  simpa only [put,Function.update_self,min_eq_left (E.limit_ok i E.optimal).1] using hle

theorem next_iff (lt : d < h) :
    E.feasible i d = true ↔ E.Allows i E.optimal (d+1) := by
  rw [feasible,decide_eq_true_eq]
  refine ⟨fun ok ↦ (E.optimal_valid.2 i).mono ok ?_ le_rfl,?_⟩
  · exact ⟨fun _ ↦ id,fun _ _ ↦ min_le_left _ _⟩
  intro hit
  rw [optimal_eq]
  exact le_limit hit lt

theorem initial_eq (E : Evidence m q h) : E.optimal.initial = E.initial :=
  (E.fill_partial le_rfl).init

inductive Derives (E : Evidence m q h) : Slot q → Nat → Prop
  | atLevel (i : Slot q) (d : Nat) (bound : d < h) (row : E.row i = true)
      (pick : ∀ l, l < d → ∀ ps, (E.inputs i)[l]? = some ps → ∀ s ∈ ps, Address m q h)
      (member : ∀ l h ps p s hs, pick l h ps p s hs ∈ s)
      (past : ∀ l h ps p s hs, old i (pick l h ps p s hs))
      (leaf : ∀ l h ps p s hs x, pick l h ps p s hs = init x → E.initial x = true)
      (lower : ∀ l h ps p s hs j u, pick l h ps p s hs = focus j u → Derives E j u.val) :
      Derives E i d

theorem Derives.feasible (ok : E.Derives i d) : E.feasible i d = true := by
  induction ok with
  | atLevel i d lt row pick mem past leaf _ ih =>
    apply (next_iff lt).mpr
    refine ⟨fun _ ↦ row,?_⟩
    intro l ps ht le s hs
    have low := Nat.lt_of_succ_lt_succ le
    refine ⟨_,mem l low ps ht s hs,past l low ps ht s hs,?_⟩
    cases a : pick l low ps ht s hs with
    | inl x =>
      change E.optimal.initial x = true
      rw [E.initial_eq]
      exact leaf _ _ _ _ _ _ x a
    | inr addr =>
      rcases addr with _|⟨j,p⟩
      · rfl
      exact ih _ _ _ _ _ _ j p a

theorem derives_iff : E.Derives i d ↔ E.feasible i d = true := by
  refine ⟨Derives.feasible,?_⟩
  induction i using WellFoundedLT.induction generalizing d with
  | ind i ih =>
    intro good
    have lt := (of_decide_eq_true good : d < E.optimal.keep i).trans_le (E.optimal_le i)
    have ok := (next_iff lt).mp good
    have slots (l : Nat) (low : l < d) ps (p : (E.inputs i)[l]? = some ps) s (hs : s ∈ ps) :=
      ok.2 _ _ p (Nat.succ_lt_succ low) _ hs
    choose pick mem past ready using slots
    refine .atLevel i d lt (ok.1 (Nat.succ_pos _)) pick mem past ?_ ?_
    · intro l low ps p s hs x eq
      have mark := ready l low ps p s hs
      rw [eq] at mark
      rw [← E.initial_eq]
      exact mark
    intro l low ps p s hs j u eq
    have mark := ready l low ps p s hs
    have old := past l low ps p s hs
    rw [eq] at mark old
    exact ih j old mark

end Evidence

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
