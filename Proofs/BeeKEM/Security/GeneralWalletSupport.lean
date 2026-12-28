module

public import Proofs.BeeKEM.Security.GeneralWalletBudget
public import Proofs.BeeKEM.Security.GeneralSelectSpan

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

variable {m k r c o j : Nat} {g : DAG} {qs : List (Query (User m))}
  {x : User m} {s : View}

def splitRows (g : DAG) (qs : List (Query (User m))) (c : Nat) (x : User m) (o : Nat) :
    View :=
  (g.atEvent o).filter fun j ↦ (x,j) ∈ Scan.updates qs ∧
    (if c ∈ g.past o then c ∈ g.past j else j ∉ g.atEvent c)

theorem mem_splitRows : j ∈ splitRows g qs c x o ↔
    j ∈ g.atEvent o ∧ Query.update x j ∈ qs ∧
      (if c ∈ g.past o then c ∈ g.past j else j ∉ g.atEvent c) := by
  rw [splitRows, Finset.mem_filter, Scan.mem_updates]

structure SplitPair (g : DAG) (qs : List (Query (User m))) (c : Nat) (x : User m)
    (s : View) (o : Nat) : Prop where
  queried : Asked qs c
  leaked : Query.compromise x s ∈ qs
  frontier : o ∈ ctou g qs s
  separate : o ∉ g.past c

def Forced (g : DAG) (qs : List (Query (User m))) (r : Nat) : Prop :=
  ∃ c x s o, SplitPair g qs c x s o ∧ (splitRows g qs c x o).card ≤ r

theorem chain_bound {f : Fin k → Nat} (steps : UpdateChain g qs x f)
    (pos : 0 < k) (last : f ⟨k-1, by omega⟩ ∈ g.atEvent o)
    (first : if c ∈ g.past o then c ∈ g.past (f ⟨0,pos⟩) else f ⟨0,pos⟩ ∉ g.atEvent c) :
    k ≤ (splitRows g qs c x o).card := by
  have sub : Finset.univ.image f ⊆ splitRows g qs c x o := by
    intro u hu
    obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hu
    refine mem_splitRows.mpr ⟨steps.before_end pos last z, steps.present z, ?_⟩
    rcases (show (⟨0,pos⟩ : Fin k) ≤ z from Nat.zero_le _).eq_or_lt with eq | lt
    · rwa [← eq]
    · have prior := steps.ordered lt
      split_ifs at first ⊢
      · exact g.past_closed _ _ prior first
      · exact fun h ↦ first (g.event_closed _ _ h prior)
  simpa [Finset.card_image_of_injective _ steps.strictMono.injective] using Finset.card_le_card sub

theorem SplitPair.bound (pair : SplitPair g qs c x s o) (safe : BeePred g k qs) :
    k ≤ (splitRows g qs c x o).card := by
  obtain ⟨a, ctr, challenge⟩ := pair.queried
  rcases safe a ctr c challenge x s pair.leaked o pair.frontier with fsu | pcs | cfs
  · have later := fsu.before
    obtain ⟨pos, f, steps, first, last⟩ := fsu
    exact chain_bound steps pos last (by rw [ite_eq_left later]; exact first)
  · exact (pair.separate pcs.before).elim
  · obtain ⟨pos, f, steps, last, first, conc⟩ := cfs
    refine chain_bound steps pos last ?_
    rw [ite_eq_right conc.2.1]
    exact fun old ↦ (Finset.mem_insert.mp old).elim (Ne.symm first.1) first.2.2

theorem Forced.bound (force : Forced g qs r) (safe : BeePred g k qs) : k ≤ r := by
  obtain ⟨_, _, _, _, pair, le⟩ := force
  exact (pair.bound safe).trans le

theorem Forced.mono {b : Nat} (force : Forced g qs r) (le : r ≤ b) : Forced g qs b := by
  obtain ⟨_, _, _, _, pair, small⟩ := force
  exact ⟨_, _, _, _, pair, small.trans le⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
