module

public import Proofs.BeeKEM.Security.CommonPackTake

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open IdealSecret SingleChallenge Wide.Select.Common.Pack

variable {U Ω : Type} {P : Suite} {n : Nat}

def Earlier (a b : Query U) : Prop :=
  ∀ x s, a = .compromise x s → 0 < issued b → ∀ i ∈ s, i < issued b

variable [DecidableEq U]

theorem prior (I : Public.Inputs U P) (k : Nat) (st : Public.State U P) (r : Request U)
    (qs : List (Query U)) (ok : Serial (Public.boundary (I.plain k st r).state.1) qs) :
    ∀ b ∈ qs, Earlier (r.record (I.plain k st r)) b := by
  intro b mem x s leak pos i seen
  apply lt_of_lt_of_le _ (ok.lower mem pos)
  cases r with
  | compromise a =>
    obtain ⟨rfl, rfl⟩ := Query.compromise.inj leak
    rcases st with ⟨_|g, used⟩
    · exact (Finset.notMem_empty _ seen).elim
    · exact lt_nextId (g.sub _ seen)
  | _ => contradiction

theorem times (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (p : ReadTree.Policy (Bits n)) (st : Public.State U P) (j : Nat)
    (a : Strategy U (Controller.Reply n (Reply U P))) (save : Transcript U → Transcript U) :
    ∃ t, Serial (Public.boundary st.1) t.log ∧ t.log.Pairwise Earlier ∧
      ((I.script k st j save a).fill out).eval p = save t := by
  induction a generalizing st j save with
  | stop b => exact ⟨⟨Public.graph st,[],b,false⟩,trivial,.nil,rfl⟩
  | ask r next ih =>
    rw [Public.Inputs.script]
    dsimp only
    obtain ⟨y,eq⟩ := Public.reading_range out p r j (I.plain k st r)
      (fun y ↦ I.script k (I.plain k st r).state (j+r.cost)
        (fun t ↦ save (t.record r (I.plain k st r))) (next y))
    obtain ⟨t,ok,chain,step⟩ := ih y (I.plain k st r).state (j+r.cost)
      (fun t ↦ save (t.record r (I.plain k st r)))
    refine ⟨t.record r (I.plain k st r),?_,.cons (prior I k st r _ ok) chain,eq.trans step⟩
    rw [Transcript.record]
    dsimp only
    rw [Serial]
    rcases issued_plain I k st r with ⟨no,same⟩ | ⟨yes,more⟩
    · exact Or.inl ⟨no,same ▸ ok⟩
    · exact Or.inr ⟨yes,more ▸ ok⟩

theorem chronology (D : Data U Ω P n) (f : Transform Ω n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat) (w : Nat → Bool)
    (ω : Coins Ω (Bits n)) : ((D.derived f).game.run A k w ω).log.Pairwise Earlier := by
  change (Public.visible ((D.derived f).game.run A k w (ω.1,ω.2))).log.Pairwise Earlier
  rw [D.derived_tree]
  obtain ⟨t,_,chain,eq⟩ := times (D.publicInputs ω.1) k
    (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p)) (Controller.schedule w ω.2)
    (none,∅) 0 (A (.inl (.ready (D.publicInputs ω.1).initial))) id
  rw [Public.Inputs.tree,eq]
  exact chain

end Opening
end Proofs.BeeKEM.Security.Live.Phase
