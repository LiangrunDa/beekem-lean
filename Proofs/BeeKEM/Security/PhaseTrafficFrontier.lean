module

public import Proofs.BeeKEM.Security.PhaseTrafficPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Frontier

open Wide.Select.Common.Pack

variable {r h : Nat}

def targets (q : Nat) (t : Transcript (User m)) : View :=
  (Scan.points t.log).filter (· ≤ q+1)

theorem target_iff : d ∈ targets q t ↔ Checkpoint t.log d ∧ d ≤ q+1 := by
  simp only [targets,Finset.mem_filter,Scan.mem_points]

def region (q : Nat) (t : Transcript (User m)) : View :=
  (targets q t).biUnion t.dag.atEvent

theorem region_iff : e ∈ region q t ↔ ∃ d ∈ targets q t, e ∈ t.dag.atEvent d :=
  Finset.mem_biUnion

def last (q : Nat) (t : Transcript (User m)) :=
  (targets q t).sup id

def personal (q : Nat) (t : Transcript (User m)) (x : User m) :=
  (region q t).filter (fun l ↦ (x,l) ∈ Scan.updates t.log)

def limit (q : Nat) (t : Transcript (User m)) (x : User m) :=
  (personal q t x).sup id

theorem personal_iff : e ∈ personal q t x ↔
    e ∈ region q t ∧ Query.update x e ∈ t.log := by
  rw [personal, Finset.mem_filter, Scan.mem_updates]

theorem last_bound (q : Nat) (t : Transcript (User m)) : last q t ≤ q+1 :=
  Finset.sup_le fun _ h ↦ (target_iff.mp h).2

theorem last_target (pos : 0 < last q t) : last q t ∈ targets q t := by
  by_cases ok : (targets q t).Nonempty
  · simpa [last] using Finset.sup_mem_of_nonempty (f := id) ok
  · rw [last,Finset.not_nonempty_iff_eq_empty.mp ok,Finset.sup_empty] at pos
    exact (Nat.lt_irrefl 0 pos).elim

theorem below (mem : d ∈ targets q t) : d ≤ last q t :=
  Finset.le_sup (f := id) mem

theorem in_region (mem : d ∈ targets q t) : d ∈ region q t :=
  region_iff.mpr ⟨d,mem,Finset.mem_insert_self ..⟩

theorem le_last (mem : e ∈ region q t) : e ≤ last q t := by
  obtain ⟨d,hit,old⟩ := region_iff.mp mem
  exact le_trans ((Finset.mem_insert.mp old).elim Eq.le (fun p ↦ (t.dag.ranked p).le)) (below hit)

theorem region_closed (q : Nat) (t : Transcript (User m)) :
    t.dag.Closed (region q t) := by
  intro u mem l prior
  obtain ⟨d,hit,old⟩ := region_iff.mp mem
  exact region_iff.mpr ⟨d,hit,(t.dag.event_closed d) _ old prior⟩

theorem limit_le (q : Nat) (t : Transcript (User m)) (x : User m) :
    limit q t x ≤ last q t :=
  Finset.sup_le fun _ h ↦ le_last (personal_iff.mp h).1

theorem at_most (mem : e ∈ region q t) (up : Query.update x e ∈ t.log) :
    e ≤ limit q t x :=
  Finset.le_sup (f := id) (personal_iff.mpr ⟨mem,up⟩)

theorem in_limit (log : EntryLog t.dag t.log) (pos : 0 < e)
    (up : Query.update x e ∈ t.log) (le : e ≤ limit q t x) : e ∈ region q t := by
  have used : (personal q t x).Nonempty := by
    by_contra no
    rw [limit,Finset.not_nonempty_iff_eq_empty.mp no,Finset.sup_empty] at le
    exact pos.not_ge le
  have tip : limit q t x ∈ personal q t x := by
    simpa [limit] using Finset.sup_mem_of_nonempty (f := id) used
  obtain ⟨mem,top⟩ := personal_iff.mp tip
  obtain ⟨d,hit,old⟩ := region_iff.mp mem
  have cp := (target_iff.mp hit).1
  exact region_iff.mpr ⟨d,hit,log.prefix (log.toActual.event cp.2.1 cp.2.2) old top pos up le⟩

theorem in_region_iff (log : EntryLog t.dag t.log) (pos : 0 < e)
    (up : Query.update x e ∈ t.log) : e ∈ region q t ↔ e ≤ limit q t x :=
  ⟨fun h ↦ at_most h up,in_limit log pos up⟩

end Frontier
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
