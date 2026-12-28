module

public import Proofs.BeeKEM.Security.SessionExample

@[expose] public section

namespace Proofs.BeeKEM.Security.OneSession

open SessionExample (graph)

variable {k c o : Nat} {qs : List (Query Unit)} {s : View}

theorem mem_updateIds : o ∈ Game.updateIds qs ↔ IsUpdate qs o := by
  constructor
  · intro h
    obtain ⟨q, hq, eq⟩ := List.mem_filterMap.mp h
    cases q <;> try contradiction
    case update u i =>
      have hi : i = o := Option.some.inj eq
      exact ⟨u, hi ▸ hq⟩
  · rintro ⟨u, hu⟩
    exact List.mem_filterMap.mpr ⟨.update u o, hu, rfl⟩

theorem mem_ctou : o ∈ ctou graph qs s ↔ o ∈ s ∧ IsUpdate qs o := by
  refine ⟨ctou_seen, fun h ↦ head_update_mem ⟨h.1, ?_⟩ h.2⟩
  intro j _
  exact Finset.notMem_empty _

theorem pair_iff (x : Unit) (update : IsUpdate qs o) :
    FSU graph k qs c x o ∨ PCS graph qs c x o ∨ CFS graph k qs c x o ↔
      k = 1 ∧ c ≠ o := by
  constructor
  · rintro (fs | pc | cf)
    · exact (Finset.notMem_empty _ fs.before).elim
    · exact (Finset.notMem_empty _ pc.before).elim
    · obtain ⟨pos, f, chain, _, _, concur⟩ := cf
      refine ⟨?_, concur.1⟩
      by_contra h
      have bad := chain.ordered (i := ⟨0, pos⟩) (j := ⟨1, by omega⟩) Nat.zero_lt_one
      exact Finset.notMem_empty _ bad
  · rintro ⟨rfl, ne⟩
    obtain ⟨u, hu⟩ := update
    have chain : UpdateChain graph qs x (fun _ : Fin 1 ↦ o) := by
      refine ⟨fun _ ↦ ?_, fun {i j} lt ↦ (lt.ne (Subsingleton.elim i j)).elim⟩
      exact (Subsingleton.elim u x) ▸ hu
    have concur : Concurrent graph c o := ⟨ne, Finset.notMem_empty _, Finset.notMem_empty _⟩
    exact .inr (.inr ⟨Nat.zero_lt_one, _, chain, Finset.mem_insert_self _ _, concur, concur⟩)

def checkLog (k : Nat) (qs : List (Query Unit)) : Bool :=
  let updates := Game.updateIds qs
  qs.all fun q ↦ match q with
    | .challenge _ _ c =>
      qs.all fun p ↦ match p with
        | .compromise _ seen =>
          updates.all fun o ↦ decide (o ∈ seen → k = 1 ∧ c ≠ o)
        | _ => true
    | _ => true

theorem checkLog_iff (k : Nat) (qs : List (Query Unit)) :
    checkLog k qs = true ↔ BeePred graph k qs := by
  unfold checkLog
  rw [List.all_eq_true]
  constructor
  · intro ok a n c hc x seen hx o ho
    obtain ⟨mem, up⟩ := mem_ctou.mp ho
    have view := List.all_eq_true.mp (ok (.challenge a n c) hc) (.compromise x seen) hx
    have check := List.all_eq_true.mp view o (mem_updateIds.mpr up)
    exact (pair_iff x up).mpr (of_decide_eq_true check mem)
  · intro safe q hq
    cases q <;> try rfl
    case challenge a n c =>
      apply List.all_eq_true.mpr
      intro p hp
      cases p <;> try rfl
      case compromise x seen =>
        apply List.all_eq_true.mpr
        intro o ho
        have up := mem_updateIds.mp ho
        apply decide_eq_true
        intro mem
        exact (pair_iff x up).mp (safe a n c hq x seen hp o (mem_ctou.mpr ⟨mem, up⟩))

end Proofs.BeeKEM.Security.OneSession
