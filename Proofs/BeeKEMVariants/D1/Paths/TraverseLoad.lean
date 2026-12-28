module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseCache
public import Proofs.BeeKEMVariants.D1.Paths.TraverseBirth

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage

variable {P S W A : Type} {Q M j i k n : ℕ} {q b : Fin Q} {f : Fin Q → Bool}
  {m : ℕ → Patch P W} {c : Cache Q M P W} {s : View}

def Covers (c : Cache Q M P W) (f : Fin Q → Bool) (m : ℕ → Patch P W) (s : View) :=
  ∀ j ∈ s, ∀ b, lookup f j = some b →
    (∀ pkt, (m j).lookup M = some pkt → c.top j = some pkt) ∧
    ∀ k, 0 < k → k < M → ∀ pkt, (m j).lookup (M-k) = some pkt →
      c.node (parent M b k) = some pkt

theorem Covers.empty (c : Cache Q M P W) (f : Fin Q → Bool) (m : ℕ → Patch P W) :
    Covers c f m ∅ := fun _ h ↦ False.elim (Finset.notMem_empty _ h)

theorem Covers.mono (ok : Covers c f m s) {v : View} (sub : v ⊆ s) :
    Covers c f m v := fun u h ↦ ok u (sub h)

theorem Covers.add (ok : Covers c f m s) (born : lookup f i = some q) :
    Covers (store c i q (m i)) f m (insert i s) := by
  intro j mem b hit
  by_cases same : j = i
  · subst j
    obtain rfl : b = q := Option.some.inj (hit.symm.trans born)
    constructor
    · intro pkt got
      rw [store_top,got]
      rfl
    intro k lo hi pkt got
    rw [store_node _ _ _ _ lo hi,got]
    rfl
  have diff : b ≠ q := by
    rintro rfl
    exact same (lookup_unique hit born)
  obtain ⟨top,node⟩ := ok j ((Finset.mem_insert.mp mem).resolve_left same) b hit
  exact ⟨fun pkt eq ↦ (store_other_top _ _ _ _ same).trans (top pkt eq),
    fun k lo hi pkt eq ↦ (store_other _ _ _ _ diff).trans (node k lo hi pkt eq)⟩

structure File (Q M : ℕ) (P W : Type) where
  event : ℕ
  birth : Fin Q
  patch : Patch P W

def Honest (f : Fin Q → Bool) (m : ℕ → Patch P W) (xs : List (File Q M P W)) :=
  ∀ e ∈ xs, lookup f e.event = some e.birth ∧ e.patch = m e.event

def load (c : Cache Q M P W) : List (File Q M P W) → Cache Q M P W
  | [] => c
  | e::rest => store (load c rest) e.event e.birth e.patch

theorem load_ok {xs : List (File Q M P W)} (old : Covers c f m s) (given : Honest f m xs) :
    Covers (load c xs) f m ((xs.map File.event).toFinset ∪ s) := by
  induction xs with
  | nil => simpa [load] using old
  | cons a as ih =>
    obtain ⟨born,e⟩ := given a List.mem_cons_self
    have tail := ih (fun b hb ↦ given b (List.mem_cons_of_mem _ hb))
    rw [load,e,List.map_cons,List.toFinset_cons,Finset.insert_union]
    exact tail.add born

noncomputable section
variable (tr : Trace Q M P S W A)

def fileAt (n : ℕ) (fallback : Fin Q) (j : ℕ) : File Q M P W :=
  ⟨j,(lookup tr.flags j).getD fallback,Recover.messages tr n j⟩

theorem files_spec (fallback : Fin Q) (le : n ≤ Q) (ids : List ℕ)
    (present : ∀ j ∈ ids, j ∈ (tr.base n).state.hist.seen) :
    let xs := ids.map (fileAt tr n fallback)
    Honest tr.flags (Recover.messages tr n) xs ∧ xs.map File.event = ids ∧
      Covers (load (Cache.empty Q M P W) xs) tr.flags (Recover.messages tr n) ids.toFinset := by
  intro xs
  have good : Honest tr.flags (Recover.messages tr n) xs := by
    intro file mem
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
    obtain ⟨b,_,born,_⟩ := (tr.sound n le).old (present j hj)
    simp [fileAt,born]
  have eq : xs.map File.event = ids := by
    rw [show xs = _ from rfl,List.map_map]
    exact List.map_id ids
  refine ⟨good,eq,?_⟩
  have ok := load_ok (Covers.empty (Cache.empty Q M P W) _ _) good
  rwa [eq,Finset.union_empty] at ok

end
end BeeKEMVariants.Dynamic.D1Traverse
