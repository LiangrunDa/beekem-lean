module

public import Proofs.BeeKEMVariants.D1.Transport.FanReady

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Head.Fan

open Security

variable {U : Type} [LinearOrder U] {d : DAG} {p t : View} {v : ℕ → Event U}
  {s : Ledger.State U} {y : U} {rs : List (Request U)} {i : ℕ}

theorem new_join (pre : d.Closed p) (sub : p ⊆ t) (closed : d.Closed t)
    (before : ¬ Active d v p y) (after : Active d v t y) :
    ∃ j ∈ t \ p, v j = .join y := by
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    have nonempty : (t \ p).Nonempty := by
      by_contra empty
      have inc : t ⊆ p := by
        intro j hj
        exact by_contra fun bad ↦ empty ⟨j, Finset.mem_sdiff.mpr ⟨hj, bad⟩⟩
      exact before (Finset.Subset.antisymm inc sub ▸ after)
    let k := (t \ p).max' nonempty
    have m : k ∈ t \ p := Finset.max'_mem ..
    obtain ⟨inside, out⟩ := Finset.mem_sdiff.mp m
    by_cases eq : v k = .join y
    · exact ⟨k, m, eq⟩
    let z := t.erase k
    have old : p ⊆ z := Finset.subset_erase.mpr ⟨sub, out⟩
    have hc : d.Closed z := by
      intro j hj a ha
      have jt := (Finset.mem_erase.mp hj).2
      refine Finset.mem_erase.mpr ⟨?_, closed j jt ha⟩
      rintro rfl
      have nj : j ∉ p := fun j0 ↦ out (pre j j0 ha)
      exact (d.ranked ha).not_ge (Finset.le_max' _ _ (Finset.mem_sdiff.mpr ⟨jt, nj⟩))
    have ready : d.past k ⊆ z :=
      fun a ha ↦ Finset.mem_erase.mpr ⟨(d.ranked ha).ne, closed k inside ha⟩
    have live : Active d v (insert k z) y := by
      rw [show insert k z = t from Finset.insert_erase inside]
      exact after
    rw [Threshold.active_next hc (Finset.notMem_erase k t) ready] at live
    have prior : Active d v z y := by
      split at live
      · exact live.1.resolve_right eq
      · exact live
    obtain ⟨j, mem, e⟩ := ih z (Finset.erase_ssubset inside) old hc prior
    have pair := Finset.mem_sdiff.mp mem
    exact ⟨j, Finset.mem_sdiff.mpr ⟨(Finset.mem_erase.mp pair.1).2, pair.2⟩, e⟩

theorem witness (mem : y ∈ normal s i rs) :
    ∃ a r, a.hist.Extends (Ledger.run s rs).hist ∧
      Ledger.plan a r = .receive y i ∧ ordinary a i y := by
  induction rs generalizing s with
  | nil => simp [normal] at mem
  | cons r rs ih =>
    rw [normal] at mem
    dsimp only at mem
    cases sent : Ledger.plan s r with
    | receive z j =>
      rw [sent] at mem
      dsimp only at mem
      split at mem
      · rename_i yes
        rcases List.mem_cons.mp mem with rfl | tail
        · obtain ⟨rfl, ok⟩ := yes
          exact ⟨s, r, Ledger.run_extends _ _, sent, ok⟩
        · exact ih tail
      · exact ih mem
    | _ => rw [sent] at mem; exact ih mem

theorem concurrent_join (mem : y ∈ cross s i rs) :
    let h := (Ledger.run s rs).hist
    ∃ j ∈ h.seen, h.event j = .join y ∧
      j ∉ h.dag.atEvent i ∧ i ∉ h.dag.atEvent j := by
  obtain ⟨main, inactive⟩ := Finset.mem_sdiff.mp mem
  obtain ⟨a, r, ext, sent, ok⟩ := witness (List.mem_toFinset.mp main)
  obtain ⟨_, _, known, fresh, _, _⟩ := Ledger.receive_origin sent
  have before : ¬ Active a.hist.dag a.hist.event (a.hist.dag.atEvent i) y :=
    fun act ↦ inactive (Roster.mem_members.mpr ((ext.active_event known).mpr act))
  rw [ordinary, Bool.and_eq_true, Policy.active_iff] at ok
  have after := ok.1
  have hc := a.hist.localClosed y
  obtain ⟨j, inside, eq⟩ := new_join (a.hist.dag.event_closed i) Finset.subset_union_right
    (joined_closed hc i) before after
  obtain ⟨joinedMem, out⟩ := Finset.mem_sdiff.mp inside
  have old := (Finset.mem_union.mp joinedMem).resolve_right out
  have seen := a.hist.sub y old
  refine ⟨j, ext.seen seen, (ext.event j seen).trans eq, ?_, ?_⟩
  · rw [ext.atEvent known]
    exact out
  · rw [ext.atEvent seen]
    exact fun h ↦ fresh (a.hist.dag.event_subset hc old h)

end Proofs.BeeKEM.Variants.C1.Head.Fan
