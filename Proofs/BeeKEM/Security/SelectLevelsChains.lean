module

public import Proofs.BeeKEM.Security.SelectLevelsLinks

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Links

variable {E : Evidence m q h} {M : Profile m q} {C : Criterion m q h}
    {a b : Address m q h} {i : Slot q} {s : Finset (Address m q h)}

variable {D : Criterion m q h} {strict : Bool} {d : Nat}

def High (C : Criterion m q h) (p : Evidence m q h → Prop) :=
  ¬ C.accepts (fun E ↦ ¬ p E)

theorem High.exists {p : Evidence m q h → Prop} (yes : High C p) : ∃ E, p E := by
  by_contra no
  exact yes (C.yes _ fun E hit ↦ no ⟨E,hit⟩)

theorem High.mono {p r : Evidence m q h → Prop} (yes : High C p)
    (imp : ∀ E, p E → r E) : High C r :=
  fun low ↦ yes (C.mono (fun E no hit ↦ no (imp E hit)) low)

inductive Chain (C : Criterion m q h) (strict : Bool) : Address m q h → Nat → Prop where
  | halt {a : Address m q h} (bad : High C (fun E ↦ stop E a)) : Chain C strict a 0
  | step {a b : Address m q h} {d : Nat} (link : High C (fun E ↦ edge strict E a b)) (tail : Chain C strict b d) :
      Chain C strict a (d+1)

theorem Chain.bound (path : Chain C strict a d) : d ≤ rank a := by
  induction path with
  | halt => exact Nat.zero_le _
  | step link _ ih =>
    obtain ⟨_,early,_⟩ := link.exists
    exact Nat.succ_le_of_lt (ih.trans_lt early)

theorem Chain.rejects (path : Chain C true a d) : C.greedy.mark a ≠ true := by
  induction path with
  | halt bad =>
    intro yes
    exact bad (C.mono (fun _ good fail ↦ stop_blocks fail good) (greedy_mark.mp yes))
  | step link _ ih =>
    intro yes
    exact link (C.mono (fun _ good e ↦ ih (forced e good)) (greedy_mark.mp yes))

theorem Chain.map {weak : Bool} (path : Chain C strict a d)
    (last : ∀ u, High C (fun E ↦ stop E u) → High D (fun E ↦ stop E u))
    (move : ∀ u v, High C (fun E ↦ edge strict E u v) → High D (fun E ↦ edge weak E u v)) :
    Chain D weak a d := by
  induction path with
  | halt bad => exact .halt (last _ bad)
  | step link _ ih => exact .step (move _ _ link) ih

def Combines (C D : Criterion m q h) : Prop :=
  ∀ p : Option (Address m q h) → Evidence m q h → Prop,
    (∀ j, D.accepts (p j)) → C.accepts (fun E ↦ ∀ j, p j E)

theorem unmarked_step (mix : Combines C D) (off : C.greedy.mark a ≠ true) :
    High D (fun E ↦ stop E a) ∨
      ∃ b, High D (fun E ↦ edge false E a b) ∧ C.greedy.mark b ≠ true := by
  by_contra no
  have halt : D.accepts (fun E ↦ ¬ stop E a) := not_not.mp (fun bad ↦ no (.inl bad))
  let p : Option (Address m q h) → Evidence m q h → Prop
    | none => fun E ↦ ¬ stop E a
    | some b => fun E ↦ edge false E a b → C.greedy.mark b = true
  have ok (j) : D.accepts (p j) := by
    cases j with
    | none => exact halt
    | some b =>
      by_cases on : C.greedy.mark b = true
      · exact D.yes _ fun _ _ ↦ on
      have zero : D.accepts (fun E ↦ ¬ edge false E a b) :=
        not_not.mp (fun bad ↦ no (.inr ⟨b,bad,on⟩))
      exact D.mono (fun _ fail link ↦ (fail link).elim) zero
  apply off
  rw [greedy_mark]
  refine C.mono (fun E all ↦ ?_) (mix p ok)
  by_contra fail
  obtain ⟨b,link,missing⟩ := (fail_step fail).resolve_left (all none)
  exact missing (all (some b) link)

theorem chain_of_unmarked (mix : Combines C D) (off : C.greedy.mark a ≠ true) :
    ∃ d, Chain D false a d := by
  induction a using (measure (@rank m q h)).wf.induction with
  | h a ih =>
    rcases unmarked_step mix off with halt | ⟨b,link,missing⟩
    · exact ⟨_,.halt halt⟩
    obtain ⟨_,early,_⟩ := link.exists
    obtain ⟨d,tail⟩ := ih b early missing
    exact ⟨_,.step link tail⟩

end Links

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
