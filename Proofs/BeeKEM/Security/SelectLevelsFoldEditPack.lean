module

public import Proofs.BeeKEM.Security.SelectLevelsFoldEditBill

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace RunBook.Repair

variable {W B : Finset Nat} {r d l k R : Nat}
    {Y V D : User m → Finset Nat} {b : User m}

variable {E : Finset (User m)}

theorem key_iff :
    (b,l) ∈ keys (restrictTo E V) (extend q E D) ↔
      b ∈ E ∧ l ∈ jobs (V b) (insert (q+2) (D b)) := by
  rw [mem_keys]
  by_cases mem : b ∈ E
  · simp [restrictTo,extend,mem]
  simp only [restrictTo,extend,mem,false_and,iff_false]
  exact fun yes ↦ not_nonempty_empty (jobs_ne.mp ⟨l,yes⟩)

theorem insert_disjoint (bound : roof W ≤ q+1) (free : Disjoint W B) :
    Disjoint W (insert (q+2) B) := by
  refine disjoint_left.mpr fun r hr mem ↦ ?_
  rcases mem_insert.mp mem with rfl|bad
  · exact (Nat.lt_succ_self (q+1)).not_ge ((below hr).trans bound)
  exact disjoint_left.mp free hr bad

theorem build (bound : ∀ b, roof (V b) ≤ q+1) (ok : ∀ b, Disjoint (V b) (D b))
    (le : bill q Y V D ≤ R) : ∃ C : Script m q R, Correct C Y V D := by
  let E := errors Y V D
  let g := fun p : User m × Nat ↦ some (record q p.1 (V p.1) (insert (q+2) (D p.1)) p.2)
  obtain ⟨C,listed,each⟩ := pack (keys (restrictTo E V) (extend q E D)) g none le
  have active (b) : enabled C b ↔ b ∈ E := by
    constructor
    · rintro ⟨j,someVal,addr⟩
      rcases listed j with eq|⟨⟨x,l⟩,key,eq⟩
      · simp [eq] at someVal
      rw [unpack,eq] at addr
      change x = b at addr
      exact addr ▸ (key_iff.mp key).1
    intro bad
    obtain ⟨l,job⟩ := (jobs_ne (W := V b)).mpr (insert_nonempty (q+2) (D b))
    obtain ⟨j,eq⟩ := each (b,l) (key_iff.mpr ⟨bad,job⟩)
    exact ⟨j,by rw [eq]; rfl,by rw [unpack,eq]; rfl⟩
  refine ⟨C,fun b ↦ ?_⟩
  split
  · rename_i on
    have free := insert_disjoint (bound b) (ok b)
    constructor
    · rintro r hr ⟨j,addr,bad⟩
      rcases listed j with eq|⟨⟨x,l⟩,key,eq⟩
      · rw [unpack,eq] at bad
        exact Atom.clear ((below hr).trans (bound b)) bad
      rw [unpack,eq] at addr bad
      change x = b at addr
      subst x
      exact record_free (bound b) (key_iff.mp key).2 free hr bad
    intro r hr
    obtain ⟨l,job,hit⟩ := record_hit (b := b) (bound b) free (mem_insert_of_mem hr)
    obtain ⟨j,eq⟩ := each (b,l) (key_iff.mpr ⟨(active b).mp on,job⟩)
    exact ⟨j,by rw [unpack,eq]; rfl,by rw [unpack,eq]; exact hit⟩
  rename_i off
  exact of_not_not fun bad ↦ off ((active b).mpr (mem_errors.mpr bad))

end RunBook.Repair

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
