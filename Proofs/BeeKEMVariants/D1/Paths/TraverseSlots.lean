module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseRebuild

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ}

namespace Address
variable {α β : Type} {f : Fin Q → Bool} {e : ℕ → Fin Q}
  {s : View} {m' : ℕ → Patch α β} {ids : List ℕ}

def preload (h : Arrays Q M α β) : List (Fin Q × Patch α β) → Arrays Q M α β
  | [] => h
  | (id,patch)::xs => (preload h xs).loadOne id.val id patch

theorem preload_ok (e : ℕ → Fin Q) (m' : ℕ → Patch α β)
    (unique : Distinct e ids.toFinset) (f : Fin Q → Bool) :
    let h := preload (Arrays.blank Q M α β) (ids.map (fun j ↦ (e j,m' j)))
    h.valid ∧ Covers (project f e h.cache) f m' ids.toFinset := by
  induction ids with
  | nil => exact ⟨Arrays.valid_blank ..,Covers.empty _ _ _⟩
  | cons i ids ih =>
    rw [List.toFinset_cons] at unique
    obtain ⟨valid,old⟩ := ih (fun j hj l hl ↦ unique _ (Finset.mem_insert_of_mem hj)
      _ (Finset.mem_insert_of_mem hl))
    obtain ⟨next,eq⟩ := Arrays.loadOne_ok valid (e i).isLt.le (e i) (m' i)
    simp only [List.map_cons,preload,List.toFinset_cons]
    rw [eq]
    exact ⟨next,add old unique⟩

def indexKeys (Q : ℕ) : List (Fin Q × Word) → Array (Option Word)
  | [] => Array.replicate Q none
  | (id,value)::xs => (indexKeys Q xs).setIfInBounds id.val (some value)

theorem key_size (xs : List (Fin Q × Word)) : (indexKeys Q xs).size = Q := by
  induction xs with
  | nil => simp [indexKeys]
  | cons x xs ih => simp [indexKeys,ih]

theorem keys_lookup (unique : Distinct e s) (mem : j ∈ s) (xs : List (ℕ × Word))
    (inside : ∀ r ∈ xs, r.1 ∈ s) :
    get (indexKeys Q (xs.map (fun r ↦ (e r.1,r.2)))) (e j).val = xs.lookup j := by
  induction xs with
  | nil => simp [indexKeys,get]
  | cons r xs ih =>
    obtain ⟨id,w⟩ := r
    have real := inside (id,w) List.mem_cons_self
    have tail := ih (fun r hr ↦ inside _ (List.mem_cons_of_mem _ hr))
    rw [List.map_cons,indexKeys,get_write _ _ _ (by rw [key_size]; exact (e id).isLt)]
    by_cases eq : id = j
    · subst id
      simp
    have diff : (e j).val ≠ (e id).val :=
      fun h ↦ eq (unique id real j mem (Fin.ext h.symm))
    rw [Function.update_of_ne diff,tail]
    rw [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm eq)]

noncomputable section
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {cache : Cache Q M (P z).PK (Bits (bits z))}
  {wallet : ℕ → Option Word}

def secretSlots (S : Setup P bits) (e : ℕ → Fin Q) (n : ℕ) (x : Fin M) (k : ℕ) :=
  (Recover.encodeHeld (message S z)
    (D1Correct.hold tr.lane (tr.step n).value.app.data x (.last k))).map (fun r ↦ (e r.1,r.2))

theorem indexed (S : Setup P bits)
    (unique : Distinct e (tr.base n).state.hist.seen)
    (mem : j ∈ (tr.base n).state.hist.seen) (x : Fin M) (k : ℕ) :
    let slots := secretSlots tr S e n x k
    slots.length ≤ k ∧ (indexKeys Q slots).size = Q ∧
      get (indexKeys Q slots) (e j).val =
        WalletAt S z tr.lane (tr.step n).value.app.data x (.last k) j := by
  refine ⟨?_,key_size _,keys_lookup unique mem _ ?_⟩
  · simp only [secretSlots,Recover.encodeHeld,List.length_map]
    exact D1Correct.hold_limit ..
  intro row hr
  obtain ⟨⟨j,sk⟩,hj,rfl⟩ := List.mem_map.mp hr
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp hj
  have same : l = j := (Prod.mk.inj eq).1
  subst j
  have birth := (Finset.mem_sort _).mp (List.mem_of_mem_take hl)
  exact (tr.base n).state.hist.sub x (Finset.mem_filter.mp birth).1

end
end Address
end BeeKEMVariants.Dynamic.D1Traverse
