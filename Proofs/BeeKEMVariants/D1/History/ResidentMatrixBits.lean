module

public import Proofs.BeeKEMVariants.D1.History.ResidentFamily

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1ResidentMatrix

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open D1LocalReady D1LocalShared

variable {K n : ℕ}

abbrev Board (K n : ℕ) := Fin K → Fin n → Bool

def product (A : Board K n) (v : Fin n → Bool) (i : Fin K) : Bool :=
  (List.finRange n).any fun j ↦ A i j && v j

def mark (j : Fin n) (a : Fin 3) : Fin (3*n) := ⟨3*j.val+a.val, by omega⟩

def entry (b : Bool) : Fin 3 := ⟨b.toNat, by cases b <;> decide⟩

def extra (b : Bool) : Fin 3 := ⟨1+b.toNat, by cases b <;> decide⟩

theorem mark_eq {i j : Fin n} {a b : Fin 3} :
    mark i a = mark j b ↔ i = j ∧ a = b := by
  simp only [mark,Fin.ext_iff]
  omega

theorem extra_ne (b : Bool) : extra b ≠ 0 := by cases b <;> decide

def selections (A : Board K n) : Input K (3*n) :=
  fun i ↦ Finset.univ.image fun j ↦ mark j (entry (A i j))

def pairsOf (v : Fin n → Bool) (cols : List (Fin n)) :=
  cols.flatMap fun j ↦ [mark j 0,mark j (extra (v j))]

def stream (v : Fin n → Bool) := pairsOf v (List.finRange n)

theorem selection_count (A : Board K n) (i : Fin K) : (selections A i).card = n := by
  have inj : Function.Injective (fun j ↦ mark j (entry (A i j))) :=
    fun _ _ h ↦ (mark_eq.mp h).1
  rw [selections,Finset.card_image_of_injective _ inj,Finset.card_univ,Fintype.card_fin]

theorem total_count (A : Board K n) : mass (selections A) = n*K := by
  have count (rows : List (Fin K)) :
      (rows.map fun i ↦ (selections A i).card).sum = n*rows.length := by
    induction rows with
    | nil => rfl
    | cons a xs ih =>
      rw [List.map_cons,List.sum_cons,selection_count,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
  simpa only [mass,List.length_finRange] using count (List.finRange K)

theorem pair_mem (v : Fin n → Bool) (cols : List (Fin n)) (j : Fin n) (b : Fin 3) :
    mark j b ∈ pairsOf v cols ↔ j ∈ cols ∧ (b = 0 ∨ b = extra (v j)) := by
  simp only [pairsOf,List.mem_flatMap,List.mem_cons,List.not_mem_nil,or_false,mark_eq]
  constructor
  · rintro ⟨i,hi,(⟨rfl,h⟩|⟨rfl,h⟩)⟩
    · exact ⟨hi,.inl h⟩
    exact ⟨hi,.inr h⟩
  rintro ⟨hi,(h|h)⟩
  · exact ⟨j,hi,.inl ⟨rfl,h⟩⟩
  exact ⟨j,hi,.inr ⟨rfl,h⟩⟩

theorem pairs_nodup (v : Fin n → Bool) (cols : List (Fin n)) (ok : cols.Nodup) :
    (pairsOf v cols).Nodup := by
  induction cols with
  | nil => exact .nil
  | cons j rest ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp ok
    change ([mark j 0,mark j (extra (v j))] ++ pairsOf v rest).Nodup
    refine List.nodup_append.mpr ⟨?_,ih tail,?_⟩
    · simp [mark_eq,(extra_ne (v j)).symm]
    intro a ha b hb eq
    subst b
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl | rfl <;> exact fresh ((pair_mem v rest j _).mp hb).1

theorem stream_length (v : Fin n → Bool) : (stream v).length = 2*n := by
  have count (cols : List (Fin n)) : (pairsOf v cols).length = 2*cols.length := by
    induction cols with
    | nil => rfl
    | cons j rest ih =>
      change ([mark j 0,mark j (extra (v j))] ++ pairsOf v rest).length = _
      simp only [List.length_append,ih,List.length_cons,List.length_nil]
      omega
  simpa only [stream,List.length_finRange] using count (List.finRange n)

theorem stream_nodup (v : Fin n → Bool) : (stream v).Nodup :=
  pairs_nodup v _ (List.nodup_finRange n)

theorem included (v : Fin n → Bool) (j : Fin n) (a : Bool) :
    mark j (entry a) ∈ (stream v).toFinset ↔ (a && v j) = false := by
  rw [List.mem_toFinset,stream,pair_mem,and_iff_right (List.mem_finRange j)]
  cases a <;> cases v j <;> decide

theorem product_false (A : Board K n) (v : Fin n → Bool) (i : Fin K) :
    product A v i = false ↔ ∀ j, (A i j && v j) = false := by
  simp [product]

theorem subset_iff (A : Board K n) (v : Fin n → Bool) (i : Fin K) :
    selections A i ⊆ (stream v).toFinset ↔ product A v i = false := by
  rw [product_false]
  constructor
  · intro sub j
    exact (included v j _).mp (sub (Finset.mem_image_of_mem
      (fun z ↦ mark z (entry (A i z))) (Finset.mem_univ j)))
  intro yes l hl
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp hl
  exact (included v j _).mpr (yes j)

theorem product_true (A : Board K n) (v : Fin n → Bool) (i : Fin K) :
    product A v i = true ↔ ∃ j, A i j = true ∧ v j = true := by
  simp [product]

end BeeKEMVariants.Dynamic.D1ResidentMatrix
