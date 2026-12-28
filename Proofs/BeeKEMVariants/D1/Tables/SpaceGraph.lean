module

public import Proofs.BeeKEMVariants.D1.Tables.SpaceSharing

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}

abbrev Edge (Q M : ℕ) := Addr Q M × Symbol Q M × Symbol Q M

def Uses (own : Finset (Fin Q)) (es : Finset (Edge Q M)) : Node (Symbol Q M) → Prop
  | .leaf (.inl u) => ∃ i ∈ own, i.val = u
  | .leaf (.inr _) => False
  | .fork (.inl _) _ _ => False
  | .fork (.inr p) a b =>
    (p,D1Path.label a,D1Path.label b) ∈ es ∧ Uses own es a ∧ Uses own es b

def Single (es : Finset (Edge Q M)) :=
  ∀ a ∈ es, ∀ b ∈ es, a.1 = b.1 → a = b

theorem unique {es : Finset (Edge Q M)} {own : Finset (Fin Q)}
    (single : Single es) {a b : Node (Symbol Q M)}
    (ha : Uses own es a) (hb : Uses own es b) (same : D1Path.label a = D1Path.label b) :
    a = b := by
  induction a generalizing b with
  | leaf u =>
    cases b with
    | leaf v => exact congrArg Node.leaf same
    | fork v l r =>
      change u = v at same
      subst v
      cases u with
      | inl => exact False.elim hb
      | inr => exact False.elim ha
  | fork u l r il ir =>
    cases u with
    | inl => exact False.elim ha
    | inr p =>
      cases b with
      | leaf v =>
        change Sum.inr p = v at same
        subst v
        exact False.elim hb
      | fork v l' r' =>
        change Sum.inr p = v at same
        subst v
        rw [Uses] at ha hb
        have eq := (Prod.mk.inj (single _ ha.1 _ hb.1 rfl)).2
        obtain ⟨ll,rr⟩ := Prod.mk.inj eq
        rw [il ha.2.1 hb.2.1 ll, ir ha.2.2 hb.2.2 rr]

def written (n : ℕ) (s : View) := s.sigma fun i ↦ ((tr.base n).book i).dirty

def parentsCount (n : ℕ) (s : View) := ∑ i ∈ s, ((tr.base n).book i).dirty.card

def alive (n : ℕ) (s : View) := s.filter fun i ↦
    ((tr.base n).state.hist.event i).row.isSome

variable (e : ℕ → Fin Q)

def edge (n : ℕ) (v : Σ _ : ℕ, ℕ) : Edge Q M :=
  let t := ((tr.base n).book v.1).nodes
  let localize := Address.symbol tr.flags e
  (parent M (e v.1) v.2, D1Path.label (rename localize (t (2*v.2))),
    D1Path.label (rename localize (t (2*v.2+1))))

def edges (n : ℕ) (s : View) := (written tr n s).image (edge tr e n)

theorem edge_key (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen)
    (distinct : Address.Distinct e s)
    (a : Σ _ : ℕ, ℕ) (ha : a ∈ written tr n s) (b : Σ _ : ℕ, ℕ) (hb : b ∈ written tr n s)
    (eq : (edge tr e n a).1 = (edge tr e n b).1) : a = b := by
  have bounded (v : Σ _ : ℕ, ℕ) (mem : v ∈ written tr n s) : v.1 ∈ s ∧ v.2 ≤ M := by
    obtain ⟨got,dirty⟩ := Finset.mem_sigma.mp mem
    obtain ⟨inside,_,size,_⟩ := dirty_in tr le (sub got)
    exact ⟨got,(Finset.mem_Ico.mp (inside dirty)).2.le.trans size⟩
  obtain ⟨ai,ak⟩ := bounded a ha
  obtain ⟨bi,bk⟩ := bounded b hb
  obtain ⟨id,idx⟩ := (parent_inj ak bk).mp eq
  exact Sigma.ext (distinct _ ai _ bi id) (heq_of_eq idx)

theorem edge_table (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen)
    (distinct : Address.Distinct e s) :
    Single (edges tr e n s) ∧ (edges tr e n s).card = parentsCount tr n s := by
  constructor
  · intro a ha b hb eq
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp hb
    rw [edge_key tr e le sub distinct u hu v hv eq]
  unfold edges
  rw [Finset.card_image_of_injOn, written,Finset.card_sigma]
  · rfl
  intro a ha b hb eq
  exact edge_key tr e le sub distinct a ha b hb (congrArg Prod.fst eq)

end BeeKEMVariants.Dynamic.Space
