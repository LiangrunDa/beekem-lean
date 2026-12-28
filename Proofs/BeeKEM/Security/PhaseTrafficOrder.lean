module

public import Proofs.BeeKEM.Security.PhaseTrafficLate
public import Proofs.BeeKEM.Security.PhaseOpeningTime

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open Wide.Select.Common.Pack
open SingleChallenge IdealSecret

variable {U Ω : Type} {P : Suite} {n : Nat}

def Ordered (a b : Query U) : Prop :=
  ∀ u c d, a = .challenge u c d → 0 < issued b → d < issued b

variable [DecidableEq U]

theorem index_lt (w : Public.Group U P) (u : U) (c : Nat) :
    (w.index u c).getD 0 < w.rank := by
  cases hit : w.index u c with
  | none => exact Nat.succ_pos _
  | some a =>
    rw [Public.Group.index] at hit
    split at hit
    · have mem := List.mem_of_getElem? hit
      rw [Public.Group.sent, List.mem_reverse, Finset.mem_sort, Finset.mem_filter] at mem
      exact lt_nextId mem.1
    · contradiction

theorem fetched_lt (st : Public.State U P) (u : U) (c : Nat) :
    (Public.fetch st u c).op < Public.boundary (Public.fetch st u c).state.1 := by
  rcases st with ⟨_|w,used⟩
  · exact Nat.succ_pos _
  · exact index_lt w u c

theorem earlier (I : Public.Inputs U P) (k : Nat) (st : Public.State U P) (r : Request U)
    (tail : List (Query U)) (ok : Serial (Public.boundary (I.plain k st r).state.1) tail) :
    ∀ b ∈ tail, Ordered (r.record (I.plain k st r)) b := by
  intro b mem u c op eq pos
  apply lt_of_lt_of_le _ (ok.lower mem pos)
  cases r with
  | challenge a d =>
    obtain ⟨rfl, rfl, rfl⟩ := Query.challenge.inj eq
    exact fetched_lt st _ _
  | _ => contradiction

theorem ordered_script (I : Public.Inputs U P) (k : Nat) (out : Public.Root U P → Bits n)
    (p : ReadTree.Policy (Bits n)) (st : Public.State U P) (j : Nat)
    (a : Strategy U (Controller.Reply n (Reply U P))) (save : Transcript U → Transcript U) :
    ∃ t, Serial (Public.boundary st.1) t.log ∧ t.log.Pairwise Ordered ∧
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
    refine ⟨t.record r (I.plain k st r),?_,.cons (earlier I k st r _ ok) chain,eq.trans step⟩
    rw [Transcript.record]
    dsimp only
    rw [Serial]
    rcases issued_plain I k st r with ⟨no,same⟩ | ⟨yes,more⟩
    · exact Or.inl ⟨no,same ▸ ok⟩
    · exact Or.inr ⟨yes,more ▸ ok⟩

theorem ordered (D : Data U Ω P n) (f : Transform Ω n)
    (A : Game.Player U (Controller.Reply n (Reply U P))) (k : Nat) (w : Nat → Bool)
    (ω : Coins Ω (Bits n)) : ((D.derived f).game.run A k w ω).log.Pairwise Ordered := by
  change (Public.visible ((D.derived f).game.run A k w (ω.1,ω.2))).log.Pairwise Ordered
  rw [D.derived_tree]
  obtain ⟨t,_,chain,eq⟩ := ordered_script (D.publicInputs ω.1) k
    (fun p ↦ f ω.1 p.op (D.rootOutput ω.1 p)) (Controller.schedule w ω.2)
    (none,∅) 0 (A (.inl (.ready (D.publicInputs ω.1).initial))) id
  rw [Public.Inputs.tree,eq]
  exact chain

end Traffic
end Proofs.BeeKEM.Security.Live.Phase
