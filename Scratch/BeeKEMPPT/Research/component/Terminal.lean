import Proofs.BeeKEM.Security.GeneralTimingPublished
import Proofs.BeeKEM.Security.GeneralWalletCapacity

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing.Terminal

variable {m k d e o : Nat} {g : DAG} {qs : List (Query (User m))} {x : User m}

theorem frontier_eq (up : IsUpdate qs o) (seen : e ∈ ctou g qs (g.atEvent o)) :
    e = o := by
  obtain ⟨h, head, last⟩ := seen
  have eq : h = o :=
    (Finset.mem_insert.mp head.1).resolve_right (head.2 _ (Finset.mem_insert_self _ _))
  subst h
  exact (latestAt_update (Finset.mem_insert_self _ _) up).mp last

theorem split_eq (sep : d ∉ g.past o) :
    splitRows g qs d x o = rotations qs (g.atEvent o) x \ rotations qs (g.atEvent d) x := by
  ext i
  rw [mem_splitRows, ite_eq_right sep, Finset.mem_sdiff, mem_rotations, mem_rotations]
  tauto

theorem last_concurrent (log : EntryLog g qs) (point : Checkpoint qs d)
    (leak : Query.compromise x (g.atEvent o) ∈ qs)
    (up : IsUpdate qs o) (conc : Concurrent g d o) (pos : 0 < k)
    (enough : counter qs (g.atEvent d) x + k ≤ counter qs (g.atEvent o) x)
    (seen : e ∈ ctou g qs (g.atEvent o)) :
    CFS g k qs d x e := by
  obtain rfl := frontier_eq up seen
  have pair : SplitPair g qs d x (g.atEvent e) e := ⟨point.1, leak, seen, conc.2.2⟩
  have sub := (log.prefix_iff (x := x) (log.toActual.event point.2.1 point.2.2)
    (log.toActual.snapshot leak)).mpr (by omega)
  have card := Finset.card_sdiff_add_card_eq_card sub
  rw [counter_eq, counter_eq] at enough
  have many : k ≤ (splitRows g qs d x e).card := by
    rw [split_eq conc.2.1]
    omega
  exact (pair.fit log conc.1 pos many).resolve_left (fun h ↦ conc.2.1 h.before)

theorem retained_iff (k earlier target rank : Nat) :
    rank + (k - (earlier - target)) < k ↔ rank < min k (earlier - target) := by
  omega

theorem sufficient (k earlier target : Nat) (perm : target ≤ earlier) :
    target + k ≤ earlier + (k - (earlier - target)) := by
  omega

#print axioms frontier_eq
#print axioms split_eq
#print axioms last_concurrent
#print axioms retained_iff
#print axioms sufficient

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing.Terminal
