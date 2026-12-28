module

public import Proofs.BeeKEMVariants.D1.Tables.CatchUpMask

@[expose] public section

namespace BeeKEMVariants.Dynamic.CatchUp
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open HotRoster

variable {M i j : Nat} {g h : Variants.C1.History (Fin M)} {s t : View}
    {x : Fin M} {idx : Range.Index} {is : List Nat}

variable {b : Batch M} {z : Buffer M} {xs : List (Key M)}

def unique : List (Key M) → List (Key M) × Nat
  | [] => ([],1)
  | x::xs =>
    let out := unique xs
    (if xs.head? = some x then out.1 else x::out.1,out.2+1)

theorem unique_spec (xs : List (Key M)) (ord : xs.Pairwise (· ≤ ·)) :
    (unique xs).1.Pairwise (· < ·) ∧
      (∀ k, k ∈ (unique xs).1 ↔ k ∈ xs) ∧ (unique xs).2 = xs.length+1 := by
  induction xs with
  | nil => simp [unique]
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    obtain ⟨tail,members,cost⟩ := ih rest
    rw [unique]
    by_cases eq : xs.head? = some x
    · have mem : x ∈ xs := List.mem_of_head? eq
      simp only [eq,↓reduceIte,cost,List.length_cons]
      refine ⟨tail,fun k ↦ ?_,trivial⟩
      rw [members,List.mem_cons]
      exact ⟨Or.inr,fun h ↦ h.elim (fun e ↦ e.symm ▸ mem) id⟩
    simp only [ite_eq_right eq,cost,List.length_cons]
    refine ⟨List.pairwise_cons.mpr ⟨?_,tail⟩,fun k ↦ by rw [List.mem_cons,members,List.mem_cons],trivial⟩
    intro k hk
    have mem := (members k).mp hk
    apply lt_of_le_of_ne (first k mem)
    rintro rfl
    cases xs with
    | nil => contradiction
    | cons y ys =>
      have le := first y List.mem_cons_self
      have reverse : y ≤ x := by
        rcases List.mem_cons.mp mem with e|later
        · exact e.ge
        exact (List.pairwise_cons.mp rest).1 _ later
      exact eq (congrArg some (le_antisymm reverse le))

def select (p : Key M → Bool) : List (Key M) → List (Key M) × Nat
  | [] => ([],1)
  | k::ks =>
    let out := select p ks
    (if p k then k::out.1 else out.1,out.2+1)

theorem select_spec (p : Key M → Bool) (xs : List (Key M)) :
    select p xs = (xs.filter p,xs.length+1) := by
  induction xs with
  | nil => rfl
  | cons k ks ih => simp [select,ih,List.filter_cons]

def Buffer.newKey (z : Buffer M) (old : Fin M → Option Nat) (k : Key M) :=
  decide (¬ (old (user k) = some (stamp k) ∧ z.pass k = true))

def Buffer.supplement (z : Buffer M) (old : Fin M → Option Nat) : List (Key M) × Nat :=
  let chosen := select (z.newKey old) z.pending
  let sorted := sort chosen.1
  let distinct := unique sorted.1
  (distinct.1,chosen.2+sorted.2+distinct.2)

theorem Models.supplement (ok : Models b z) (old : Fin M → Option Nat)
    {n : Nat} (bound : z.pending.length ≤ n) :
    (z.supplement old).1 = b.extra old ∧ (z.supplement old).2 ≤ sorting n + 2*n + 2 := by
  let xs := z.pending.filter (z.newKey old)
  have len : xs.length ≤ n := (List.length_filter_le ..).trans bound
  obtain ⟨p,ord,cost⟩ := sort_spec xs len
  obtain ⟨distinct,mem,c2⟩ := unique_spec _ ord
  rw [Buffer.supplement,select_spec]
  constructor
  · apply List.Pairwise.eq_of_mem_iff distinct (Batch.extra_sorted _ _)
    intro k
    rw [mem,p.mem_iff]
    change k ∈ z.pending.filter (z.newKey old) ↔ _
    rw [List.mem_filter,Batch.extra,Finset.mem_sort,Finset.mem_filter,← ok.pending,List.mem_toFinset]
    simp only [Buffer.newKey,decide_eq_true_eq,ok.pass]
  change z.pending.length + 1 + (sort xs).2 + (unique (sort xs).1).2 ≤ _
  rw [c2,p.length_eq]
  omega

end BeeKEMVariants.Dynamic.CatchUp
