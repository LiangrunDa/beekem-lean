module

import Proofs.BeeKEM.Security.LiveDerived

namespace Proofs.BeeKEM.Security.Live.ActionErasure

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n : Nat}

theorem same (g : DAG) (k : Nat) (ys qs : List (Query U))
    (updates : ∀ y i, Query.update y i ∈ ys ↔ Query.update y i ∈ qs)
    (reads : ∀ y i c, Query.challenge y i c ∈ ys ↔ Query.challenge y i c ∈ qs)
    (views : ∀ y s, s ≠ ∅ → (Query.compromise y s ∈ ys ↔ Query.compromise y s ∈ qs)) :
    BeePred g k ys ↔ BeePred g k qs := by
  have chains (x : U) (f : Fin k → Nat) :
      UpdateChain g ys x f ↔ UpdateChain g qs x f :=
    ⟨fun a ↦ ⟨fun i ↦ (updates _ _).mp (a.present i), a.ordered⟩,
      fun a ↦ ⟨fun i ↦ (updates _ _).mpr (a.present i), a.ordered⟩⟩
  have pair (c : Nat) (x : U) (s : View) :
      (Query.compromise x s ∈ ys → ∀ o ∈ ctou g ys s,
         FSU g k ys c x o ∨ PCS g ys c x o ∨ CFS g k ys c x o) ↔
      (Query.compromise x s ∈ qs → ∀ o ∈ ctou g qs s,
         FSU g k qs c x o ∨ PCS g qs c x o ∨ CFS g k qs c x o) := by
    by_cases h : s = ∅
    · subst s
      exact ⟨fun _ _ _ m ↦ (Finset.notMem_empty _ (ctou_seen m).1).elim,
             fun _ _ _ m ↦ (Finset.notMem_empty _ (ctou_seen m).1).elim⟩
    simp only [ctou, Set.mem_ofPred_eq, LatestAt, IsUpdate, FSU, PCS, CFS,
      updates, views x s h, chains]
  simp only [BeePred, reads, pair]

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (st : Controller.State U (State U Ω P) × Nat)

theorem snapshot (u : U) :
    let a := (D.derived f).game.call k ω st (.compromise u) none
    a.state = st ∧ (Request.compromise u).record a = .compromise u (st.1.1.inbox u) ∧
      a.autoWin = false ∧ (Request.compromise u).cost = 0 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem reveal (u : U) (i : Nat) (h : D.controller.read st.1 u i = none) :
    let a := (D.derived f).game.call k ω st (.reveal u i) none
    a.state = st ∧ (Request.reveal u i).record a = .reveal u i ∧ a.reply = .inr none ∧
      a.autoWin = false ∧ (Request.reveal u i).cost = 0 := by
  dsimp only
  refine ⟨?_,rfl,?_,rfl,rfl⟩
  · change ((D.controller.fetch st.1 u i).state, st.2) = st
    simp [Controller.fetch,h]
  · rw [D.derived_reveal]
    simp [Controller.fetch,h]

end Proofs.BeeKEM.Security.Live.ActionErasure

#print axioms Proofs.BeeKEM.Security.Live.ActionErasure.same
#print axioms Proofs.BeeKEM.Security.Live.ActionErasure.snapshot
#print axioms Proofs.BeeKEM.Security.Live.ActionErasure.reveal
