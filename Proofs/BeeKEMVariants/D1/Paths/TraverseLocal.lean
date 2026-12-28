module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseAcceptCost

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage

namespace Address

variable {P W : Type} {M Q i j k : ℕ} {s : View} {b q : Fin Q}
  {f : Fin Q → Bool} {m : ℕ → Patch P W}
  {e : ℕ → Fin Q} {c : Cache Q M P W}

def proofSlot (f : Fin Q → Bool) (e : ℕ → Fin Q) (q : Fin Q) :=
  e ((Birth.issued f q.val).length+1)

def addr (f : Fin Q → Bool) (e : ℕ → Fin Q) (a : Addr Q M) : Addr Q M :=
  let u := finProdFinEquiv.symm a
  slot (proofSlot f e u.1) u.2

def symbol (f : Fin Q → Bool) (e : ℕ → Fin Q) : Symbol Q M → Symbol Q M :=
  Sum.map (fun j ↦ (e j).val) (addr f e)

def project (f : Fin Q → Bool) (e : ℕ → Fin Q) (c : Cache Q M P W) : Cache Q M P W :=
  ⟨fun a ↦ c.node (addr f e a),fun j ↦ c.top (e j).val⟩

theorem slot_eq (born : lookup f i = some q) (e : ℕ → Fin Q) (o : Fin (M+1)) :
    addr f e (slot q o) = slot (e i) o := by
  simp [addr,slot,proofSlot,(lookup_iff.mp born).2]

theorem node_eq (born : lookup f i = some q) (e : ℕ → Fin Q) (k : ℕ) :
    addr f e (parent M q k) = parent M (e i) k := slot_eq born _ _

theorem names_eq (born : lookup f i = some q) (e : ℕ → Fin Q) :
    symbol f e ∘ names M q = names M (e i) := by
  funext k
  exact congrArg Sum.inr (node_eq born e k)

def Distinct (e : ℕ → Fin Q) (s : View) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, e i = e j → i = j

theorem add (old : Covers (project f e c) f m s)
    (distinct : Distinct e (insert i s)) :
    Covers (project f e (store c (e i).val (e i) (m i))) f m (insert i s) := by
  intro j mem b hit
  have node (k : ℕ) := node_eq (M := M) hit e k
  dsimp only [project]
  by_cases eq : j = i
  · subst j
    constructor
    · intro p pkt
      rw [store_top,pkt]
      rfl
    intro k lo hi p pkt
    rw [node,store_node _ _ _ _ lo hi,pkt]
    rfl
  have ne : e j ≠ e i := fun h ↦ eq (distinct _ mem _ (Finset.mem_insert_self ..) h)
  have nval : (e j).val ≠ (e i).val := fun he ↦ ne (Fin.ext he)
  obtain ⟨top,past⟩ := old j ((Finset.mem_insert.mp mem).resolve_left eq) b hit
  constructor
  · intro p pkt
    exact (store_other_top _ _ _ _ nval).trans (top p pkt)
  intro k lo hi p pkt
  have row := past k lo hi p pkt
  dsimp only [project] at row
  rw [node] at row ⊢
  exact (store_other _ _ _ _ ne).trans row

def exampleSlots (fallback : Fin Q) (π : Equiv.Perm (Fin Q)) (i : ℕ) : Fin Q :=
  π (if h : i-1 < Q then ⟨i-1,h⟩ else fallback)

theorem possible {S A : Type} (tr : Trace Q M P S W A) (n : ℕ) (le : n ≤ Q)
    (fallback : Fin Q) (π : Equiv.Perm (Fin Q)) :
    Distinct (exampleSlots fallback π) (tr.base n).state.hist.seen := by
  intro i hi j hj eq
  obtain ⟨b,_,hb,_⟩ := (tr.sound n le).old hi
  obtain ⟨q,_,hq,_⟩ := (tr.sound n le).old hj
  have ib := bounded hb
  have jb := bounded hq
  simp only [exampleSlots,dite_eq_left (show i-1 < Q by omega),
    dite_eq_left (show j-1 < Q by omega)] at eq
  have he : i-1 = j-1 := congrArg Fin.val (π.injective eq)
  omega

end Address
end BeeKEMVariants.Dynamic.D1Traverse
