import Proofs.BeeKEM.Security.GeneralTimingPublished

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing.ObservedWindow

variable {m k c r e : Nat} {g : DAG}
  {qs front back : List (Query (User m))} {x : User m} {v s : View}

theorem count_increment (log : EntryLog g qs) (vpos : Positive g v) (spos : Positive g s)
    (sub : v ⊆ s) (mem : e ∈ v) (up : Query.update x e ∈ qs) :
    Scan.issuedAfter qs v x e + counter qs s x ≤
      Scan.issuedAfter qs s x e + counter qs v x := by
  let a := (Scan.personalEvents qs v x).filter (e < ·)
  let b := Security.rotations qs s x \ Security.rotations qs v x
  let t := (Scan.personalEvents qs s x).filter (e < ·)
  have subset : Security.rotations qs v x ⊆ Security.rotations qs s x := by
    intro i hi
    obtain ⟨hv, rot⟩ := mem_rotations.mp hi
    exact mem_rotations.mpr ⟨sub hv, rot⟩
  have unseen (i : Nat) (hi : i ∈ b) : i ∉ v := by
    obtain ⟨here, outside⟩ := Finset.mem_sdiff.mp hi
    exact fun old ↦ outside (mem_rotations.mpr ⟨old, (mem_rotations.mp here).2⟩)
  have dis : Disjoint a b := by
    refine Finset.disjoint_left.mpr fun i ha hb ↦ ?_
    exact unseen i hb (Scan.mem_personalEvents.mp (Finset.mem_filter.mp ha).1).1
  have bound : a ∪ b ⊆ t := by
    intro i hi
    rcases Finset.mem_union.mp hi with ha | hb
    · obtain ⟨reg, lt⟩ := Finset.mem_filter.mp ha
      obtain ⟨hv, event⟩ := Scan.mem_personalEvents.mp reg
      exact Finset.mem_filter.mpr ⟨Scan.mem_personalEvents.mpr ⟨sub hv, event⟩, lt⟩
    · obtain ⟨hs, event⟩ := mem_rotations.mp (Finset.mem_sdiff.mp hb).1
      refine Finset.mem_filter.mpr ⟨Scan.mem_personalEvents.mpr ⟨hs, .inr event⟩, ?_⟩
      exact lt_of_not_ge fun le ↦ unseen i hb (log.prefix vpos mem up (spos.pos i hs) event le)
  have h := Finset.card_le_card bound
  rw [Finset.card_union_of_disjoint dis] at h
  have hb : b.card + (Security.rotations qs v x).card = (Security.rotations qs s x).card :=
    Finset.card_sdiff_add_card_eq_card subset
  rw [counter_eq, counter_eq]
  change a.card + _ ≤ t.card + _
  omega

theorem retained_bound (log : EntryLog g qs) (safe : BeePred g k qs)
    (pt : Checkpoint qs c) (leak : AtLeak g qs x s front back r) (before : c < r)
    (vpos : Positive g v) (sub : v ⊆ s) (mem : e ∈ v) (up : Query.update x e ∈ qs)
    (kept : Scan.issuedAfter qs s x e < k) :
    Scan.issuedAfter qs v x e <
      min k (counter qs v x - counter qs (g.atEvent c) x) := by
  have spos := log.toActual.snapshot leak.leak
  have inc := count_increment log vpos spos sub mem up
  have gap := leak.published_gap log safe pt before ⟨e, sub mem, x, up⟩
  have mono : counter qs v x ≤ counter qs s x := by
    rw [counter_eq, counter_eq]
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hv, rot⟩ := mem_rotations.mp hi
    exact mem_rotations.mpr ⟨sub hv, rot⟩
  omega

#print axioms count_increment
#print axioms retained_bound

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing.ObservedWindow
