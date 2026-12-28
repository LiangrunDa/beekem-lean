module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseArray
public import Proofs.BeeKEMVariants.D1.Paths.TraverseBudget

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ}

namespace Arrays
variable {α β : Type} {f : Fin Q → Bool} {messages : ℕ → Patch α β}
  {s : View} {h : Arrays Q M α β}

def loadAll (h : Arrays Q M α β) : List (File Q M α β) → Arrays Q M α β
  | [] => h
  | e::xs => (loadAll h xs).loadOne e.event e.birth e.patch

theorem loadAll_ok (ok : h.valid) {xs : List (File Q M α β)}
    (given : Honest f messages xs) :
    (h.loadAll xs).valid ∧ (h.loadAll xs).cache = load h.cache xs := by
  induction xs with
  | nil => exact ⟨ok,rfl⟩
  | cons a xs ih =>
    obtain ⟨valid,eq⟩ := ih (fun b hb ↦ given b (List.mem_cons_of_mem _ hb))
    obtain ⟨born,_⟩ := given a List.mem_cons_self
    rw [loadAll,load,← eq]
    exact loadOne_ok valid (bounded born).2 a.birth a.patch

theorem loaded {xs : List (File Q M α β)} (ok : h.valid)
    (old : Covers h.cache f messages s) (given : Honest f messages xs) :
    (h.loadAll xs).valid ∧
      Covers (h.loadAll xs).cache f messages ((xs.map File.event).toFinset ∪ s) := by
  obtain ⟨valid,eq⟩ := loadAll_ok ok given
  rw [eq]
  exact ⟨valid,load_ok old given⟩

def read (h : Arrays Q M (P z).PK (Bits (bits z))) (C : Local) (W : Wire P)
    (i : ℕ) (wallet : ℕ → Option Word) (f : D1Reset.Header Q M) :=
  run C z (source W z h.cache i) wallet f

def receive (h : Arrays Q M (P z).PK (Bits (bits z))) (C : Local) (W : Wire P)
    (i : ℕ) (q : Fin Q) (xs : Patch (P z).PK (Bits (bits z)))
    (wallet : ℕ → Option Word) (f : D1Reset.Header Q M) :=
  let updated := h.loadOne i q xs
  (updated,updated.read (z := z) C W i wallet f)

theorem receive_ok {h : Arrays Q M (P z).PK (Bits (bits z))}
    (ok : h.valid) (born : lookup f i = some q)
    (C : Local) (W : Wire P) (xs : Patch (P z).PK (Bits (bits z)))
    (wallet : ℕ → Option Word) (hdr : D1Reset.Header Q M) :
    let r := h.receive (z := z) C W i q xs wallet hdr
    let ref := process C W z h.cache i q xs wallet hdr
    r.1.valid ∧ r.1.cache = ref.1 ∧ r.2 = ref.2 := by
  obtain ⟨valid,eq⟩ := loadOne_ok ok (bounded born).2 q xs
  dsimp only [receive,read,process]
  rw [eq]
  exact ⟨valid,rfl,rfl⟩

end Arrays

noncomputable section
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {cache : Cache Q M (P z).PK (Bits (bits z))}
  {wallet : ℕ → Option Word}
  {h : Arrays Q M (P z).PK (Bits (bits z))}

theorem from_inbox (le : n ≤ Q) (fallback : Fin Q) (ids : List ℕ)
    (ids_ok : ids.toFinset = (tr.base n).state.hist.inbox x)
    (past : (tr.base n).state.hist.dag.past i ⊆ (tr.base n).state.hist.inbox x) :
    let xs := ids.map (fileAt tr n fallback)
    let db := (Arrays.blank Q M (P z).PK (Bits (bits z))).loadAll xs
    db.valid ∧ Covers db.cache tr.flags (Recover.messages tr n)
      ((tr.base n).state.hist.dag.past i) := by
  have present (j : ℕ) (hj : j ∈ ids) := (tr.base n).state.hist.sub x
    (ids_ok ▸ List.mem_toFinset.mpr hj : j ∈ (tr.base n).state.hist.inbox x)
  obtain ⟨given,eq,_⟩ := files_spec tr fallback le ids present
  obtain ⟨valid,got⟩ := Arrays.loaded (Arrays.valid_blank Q M _ _) (Covers.empty _ _ _) given
  rw [eq,ids_ok,Finset.union_empty] at got
  exact ⟨valid,got.mono past⟩

end
end BeeKEMVariants.Dynamic.D1Traverse
