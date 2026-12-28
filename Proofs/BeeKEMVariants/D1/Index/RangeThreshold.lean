module

public import Proofs.BeeKEMVariants.D1.Index.RangeQuery
public import Proofs.BeeKEMVariants.D1.Protocol.Threshold

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.Range.Index

open Boundary Threshold

def step (s : Index) (real : Bool) (past : Nat) : Index :=
  if real then s.push past else s

structure Represents {U : Type} (d : DAG) (v : Nat → Event U) (w : View) (s : Index) : Prop where
  built : Built s
  count : s.n = size v w
  cuts : ∀ t, s.ask t = true ↔ t ∈ stack d v w

variable {U : Type} {d : DAG} {v : Nat → Event U} {w : View} {s : Index}
  {i t : Nat} {g h : History U} {x creator : U} {a : Event U}

theorem represents_empty (d : DAG) (v : Nat → Event U) : Represents d v ∅ empty := by
  refine ⟨.init, ?_, ?_⟩
  · simp [empty, size, structuralView]
  · intro t
    rw [ask_spec (empty_valid (fun _ ↦ 0)), stack_empty, Finset.mem_singleton]
    change t ≤ 0 ∧ Above _ t 0 t ↔ _
    exact ⟨fun ht ↦ Nat.eq_zero_of_le_zero ht.1, fun eq ↦ by
      subst t
      exact ⟨Nat.le_refl _, fun _ _ _ ↦ Nat.zero_le _⟩⟩

theorem Represents.past_le (rep : Represents d v w s) (ready : d.past i ⊆ w) :
    size v (d.past i) ≤ s.n := by
  rw [rep.count]
  exact Finset.card_le_card (Finset.filter_subset_filter _ ready)

theorem Represents.step (rep : Represents d v w s) (hc : d.Closed w)
    (hi : i ∉ w) (ready : d.past i ⊆ w) :
    Represents d v (insert i w) (s.step (v i).structural (size v (d.past i))) := by
  unfold Index.step
  split
  · rename_i real
    obtain ⟨p, valid⟩ := rep.built.valid
    refine ⟨rep.built.push (rep.past_le ready), ?_, ?_⟩
    · rw [push_n, rep.count, size, size, structural_insert, ite_eq_left real,
        Finset.card_insert_of_notMem (structural_out v hi)]
    · intro t
      rw [push_spec valid, rep.count, rep.cuts, stack_insert hc hi ready, ite_eq_left real,
        Finset.mem_insert, trim, Finset.mem_filter]
  · rename_i grant
    refine ⟨rep.built, ?_, ?_⟩
    · rw [rep.count, size, size, structural_insert, ite_eq_right grant]
    · intro t
      rw [rep.cuts, stack_insert hc hi ready, ite_eq_right grant]

theorem Represents.stable (rep : Represents g.dag g.event w s)
    (ext : g.Extends h) (sub : w ⊆ g.seen) : Represents h.dag h.event w s := by
  refine ⟨rep.built, ?_, ?_⟩
  · rw [rep.count, size, size, ext.structure_eq sub]
  · intro t
    rw [stack_stable ext sub, rep.cuts]

theorem Represents.suffix {zs : List Nat} (rep : Represents d v w s) (top : Topo d w zs)
    (hc : d.Closed w) : s.ask t = true ↔ t ≤ size v w ∧
      ∀ j ∈ (structuralOrder v zs).drop t, t ≤ size v (d.past j) :=
  (rep.cuts t).trans (stack_suffix top hc)

variable [DecidableEq U]

theorem Represents.join (rep : Represents d v w s) (hc : d.Closed w)
    (hi : i ∉ w) (ready : d.past i ⊆ w) (act : v i = .join x) :
    Active d v (insert i w) x ↔
      (removals v w x).card = (removals v (d.past i) x).card ∧
        s.ask (tau d v (d.past i) x) = true := by
  rw [join_iff hc hi ready act, rep.cuts]

theorem Represents.update_arrival (rep : Represents g.dag g.event w s)
    (allow : Roster.Permit g creator (.update x) a)
    (sub : w ⊆ g.seen) (hc : g.dag.Closed w) (ready : g.inbox x ⊆ w) :
    let next := g.publish a
    let past := g.inbox x
    Active next.dag next.event (insert g.rank w) x ↔
      if Policy.joined x a then
        (removals g.event w x).card = (removals g.event past x).card ∧
          s.ask (tau g.dag g.event past x) = true
      else Active g.dag g.event w x ∧ tau g.dag g.event w x ≤ size g.event past := by
  dsimp only
  rw [rep.cuts]
  exact (Threshold.update_arrival allow sub hc ready).2.2.1

end Proofs.BeeKEM.Variants.C1.Range.Index
