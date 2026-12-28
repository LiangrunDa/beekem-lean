module

public import Proofs.BeeKEM.Security.CommonIntervalBranches

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins

open Neighborhood (Coord)

variable {m q : Nat} {t : Transcript (User m)} {s u : Finset (Coord m q)}
  {x y : Coord m q}

def unrelated (t : Transcript (User m)) (s : Finset (Coord m q)) (x : Coord m q) :
    Finset (Coord m q) :=
  s.filter fun b ↦ ¬ Needs t x b ∧ ¬ Needs t b x

theorem mem_unrelated : y ∈ unrelated t s x ↔ y ∈ s ∧ ¬ Needs t x y ∧ ¬ Needs t y x :=
  Finset.mem_filter

theorem unrelated_self (t : Transcript (User m)) (s : Finset (Coord m q)) (x : Coord m q) :
    x ∉ unrelated t s x :=
  fun h ↦ (mem_unrelated.mp h).2.1 (Needs.refl _ _)

theorem unrelated_subset (t : Transcript (User m)) (s : Finset (Coord m q)) (x : Coord m q) :
    unrelated t s x ⊆ s.erase x := by
  intro b mem
  exact Finset.mem_erase.mpr
    ⟨fun eq ↦ unrelated_self t s x (eq ▸ mem), (mem_unrelated.mp mem).1⟩

theorem unrelated_less (t : Transcript (User m)) (hx : x ∈ s) : unrelated t s x ⊂ s :=
  (unrelated_subset _ _ _).trans_ssubset (Finset.erase_ssubset hx)

theorem unrelated_card (hx : x ∈ s) (hy : y ∈ s) (ne : x ≠ y) (dep : Needs t x y) :
    (unrelated t s x).card + 2 ≤ s.card := by
  have sub : unrelated t s x ⊆ (s.erase x).erase y := by
    intro z mem
    refine Finset.mem_erase.mpr ⟨?_, unrelated_subset _ _ _ mem⟩
    rintro rfl
    exact (mem_unrelated.mp mem).2.1 dep
  have inside := Finset.mem_erase.mpr ⟨ne.symm, hy⟩
  have le := Finset.card_le_card sub
  have pos := Finset.card_pos.mpr ⟨_, inside⟩
  rw [Finset.card_erase_of_mem inside, Finset.card_erase_of_mem hx] at le
  rw [Finset.card_erase_of_mem hx] at pos
  omega

theorem unrelated_add (hx : x ∈ s) (choice : u ∈ choices t (unrelated t s x)) :
    insert x u ∈ choices t s ∧ (insert x u).card = u.card+1 := by
  have sub := (mem_choices.mp choice).1
  have sep : Separated t {x} (unrelated t s x) := by
    intro c hc d hd
    obtain rfl := Finset.mem_singleton.mp hc
    exact (mem_unrelated.mp hd).2
  have includes : {x} ∪ unrelated t s x ⊆ s :=
    Finset.union_subset (Finset.singleton_subset_iff.mpr hx) (Finset.filter_subset ..)
  have first : ({x} : Finset (Coord m q)) ∈ choices t {x} :=
    mem_choices.mpr ⟨Finset.Subset.refl _, by simp⟩
  refine ⟨?_, Finset.card_insert_of_notMem (fun h ↦ unrelated_self _ _ _ (sub h))⟩
  simpa only [Finset.singleton_union] using choices_mono includes (sep.join first choice)

theorem unrelated_choices (t : Transcript (User m)) (s : Finset (Coord m q)) (x : Coord m q) :
    (choices t s).card ≤ (choices t (s.erase x)).card + (choices t (unrelated t s x)).card := by
  have no : ((choices t s).filter fun f ↦ x ∉ f).card ≤ (choices t (s.erase x)).card := by
    apply Finset.card_le_card
    intro f hf
    obtain ⟨mem, absent⟩ := Finset.mem_filter.mp hf
    obtain ⟨sub, free⟩ := mem_choices.mp mem
    exact mem_choices.mpr ⟨fun z hz ↦ Finset.mem_erase.mpr
      ⟨fun eq ↦ absent (eq ▸ hz), sub hz⟩, free⟩
  have yes : ((choices t s).filter fun f ↦ x ∈ f).card ≤ (choices t (unrelated t s x)).card := by
    apply Finset.card_le_card_of_injOn (fun f ↦ f.erase x)
    · intro f hf
      obtain ⟨mem, present⟩ := Finset.mem_filter.mp hf
      obtain ⟨sub, free⟩ := mem_choices.mp mem
      apply mem_choices.mpr
      refine ⟨?_, free.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _))⟩
      intro z hz
      obtain ⟨diff, owned⟩ := Finset.mem_erase.mp hz
      exact mem_unrelated.mpr ⟨sub owned, fun dep ↦ diff.symm (free.eq present owned dep),
        fun dep ↦ diff (free.eq owned present dep)⟩
    · intro f hf g hg eq
      have one := (Finset.mem_filter.mp hf).2
      have two := (Finset.mem_filter.mp hg).2
      exact (Finset.insert_erase one).symm.trans
        ((congrArg (insert x) eq).trans (Finset.insert_erase two))
  have bound := Nat.add_le_add yes no
  rw [Finset.card_filter_add_card_filter_not, Nat.add_comm] at bound
  exact bound

theorem comparable_pair (notFree : ¬ IsAntichain (Needs t) (s : Set (Coord m q))) :
    ∃ x ∈ s, ∃ y ∈ s, x ≠ y ∧ Needs t x y := by
  by_contra missing
  exact notFree (fun x hx y hy ne dep ↦ missing ⟨x, hx, y, hy, ne, dep⟩)

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pins
