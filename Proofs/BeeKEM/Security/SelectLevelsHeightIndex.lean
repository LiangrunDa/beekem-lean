module

public import Proofs.BeeKEM.Security.SelectLevelsCrossings

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

def embed : Address m q h → Address m q (h+1)
  | .inl x => init x
  | .inr (.inl (i,l)) => spare i l.castSucc
  | .inr (.inr (i,l)) => focus i l.castSucc

def includeRoot : Address m q h ⊕ Slot q → Address m q (h+1) :=
  Sum.elim embed (fun i ↦ focus i (Fin.last h))

theorem includeRoot_injective : Function.Injective (includeRoot (m := m) (q := q) (h := h)) := by
  rintro (x|i) (y|j) <;> try rcases x with _ | ⟨_,_⟩ | ⟨_,_⟩
  all_goals try rcases y with _ | ⟨_,_⟩ | ⟨_,_⟩
  all_goals simp [includeRoot,embed,focus,spare,init,Fin.castSucc_inj,Fin.castSucc_ne_last,
    ne_comm (a := Fin.last h)]

theorem embed_injective : Function.Injective (embed (m := m) (q := q) (h := h)) :=
  fun _ _ eq ↦ Sum.inl.inj (includeRoot_injective (a₁ := .inl _) (a₂ := .inl _) eq)

def ordinal (m q h : Nat) : Index m q h ↪ Index m q (h+1) :=
  ((code m q h).symm.toEmbedding.trans ⟨embed,embed_injective⟩).trans (code m q (h+1)).toEmbedding

theorem old_embed (j : Slot q) (a : Address m q h) : old j (embed a) ↔ old j a := by
  rcases a with _ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl

variable (j : Slot q) (tab : Table P m q (h+1)) {p : P.PK}

def shortTable : Table P m q h := tab ∘ embed

theorem key_ordinal (b : Index m q h) :
    allKeys tab (ordinal m q h b) = allKeys (shortTable tab) b := by
  simp [allKeys,ordinal,shortTable]

theorem mem_large (mem : p ∈ List.ofFn (prior j (shortTable tab))) :
    p ∈ List.ofFn (prior j tab) := by
  rw [← recipient_eq _ _ mem]
  exact prior_mem ((old_embed j _).mpr (recipient_old j (shortTable tab) p))

def swap (p : P.PK) : Equiv.Perm (Index m q (h+1)) :=
  if p ∈ List.ofFn (prior j (shortTable tab)) then
    Equiv.swap (ordinal m q h (recipient j (shortTable tab) p)) (recipient j tab p)
  else Equiv.refl _

def reorder (b : Index m q (h+1)) : Index m q (h+1) :=
  swap j tab (allKeys tab b) b

theorem reorder_key (b : Index m q (h+1)) : allKeys tab (reorder j tab b) = allKeys tab b := by
  unfold reorder swap
  split
  · rename_i mem
    rw [Equiv.swap_apply_def]
    split
    · exact recipient_eq j tab (mem_large j tab mem)
    split
    · rw [key_ordinal]
      exact recipient_eq _ _ mem
    rfl
  rfl

theorem twice : Function.Involutive (reorder j tab) := by
  intro b
  change swap j tab (allKeys tab (reorder j tab b)) (reorder j tab b) = b
  rw [reorder_key]
  unfold reorder swap
  split
  · exact Equiv.swap_apply_self _ _ _
  rfl

def route : Index m q h ↪ Index m q (h+1) :=
  (ordinal m q h).trans ⟨reorder j tab,(twice j tab).injective⟩

theorem route_recipient (mem : p ∈ List.ofFn (prior j (shortTable tab))) :
    route j tab (recipient j (shortTable tab) p) = recipient j tab p := by
  change reorder j tab (ordinal m q h (recipient j (shortTable tab) p)) = _
  rw [reorder,key_ordinal,recipient_eq _ _ mem,swap,ite_eq_left mem,Equiv.swap_apply_left]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Height
