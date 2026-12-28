module

public import Proofs.BeeKEM.Security.SelectLevelsCollectPrice

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Padding

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {Q : Nat} (le : q ≤ Q)

theorem slot_val (j : Slot q) : (Collect.slot le j).val = j.val := rfl

theorem slot_eq {i : Nat} (bound : i ≤ q+1) :
    Collect.slot le (Repeated.slot q i) = Repeated.slot Q i :=
  Fin.ext (by rw [slot_val,Repeated.slot_val bound,Repeated.slot_val (by omega : i ≤ Q+1)])

def embed : Address m q h → Address m Q h
  | .inl x => init x
  | .inr (.inl (i,l)) => spare (Collect.slot le i) l
  | .inr (.inr (i,l)) => focus (Collect.slot le i) l

theorem embed_injective : Function.Injective (embed (m := m) (h := h) le) := by
  rintro (x|⟨i,l⟩|⟨i,l⟩) (y|⟨j,r⟩|⟨j,r⟩) eq <;>
    simp [embed,focus,spare,init] at eq ⊢ <;> exact eq

def ordinal (m h : Nat) : Index m q h ↪ Index m Q h :=
  ((code m q h).symm.toEmbedding.trans ⟨embed le,embed_injective le⟩).trans (code m Q h).toEmbedding

theorem old_embed (j : Slot q) (a : Address m q h) :
    old (Collect.slot le j) (embed le a) ↔ old j a := by
  rcases a with _ | ⟨_,_⟩ | ⟨_,_⟩ <;> rfl

variable (j : Slot q) (tab : Table P m Q h) {p : P.PK}

def shortTable : Table P m q h := tab ∘ embed le

theorem key_ordinal (b : Index m q h) :
    allKeys tab (ordinal le m h b) = allKeys (shortTable le tab) b := by
  simp [allKeys,ordinal,shortTable]

theorem mem_large (mem : p ∈ List.ofFn (prior j (shortTable le tab))) :
    p ∈ List.ofFn (prior (Collect.slot le j) tab) := by
  rw [← recipient_eq _ _ mem]
  exact prior_mem ((old_embed le j _).mpr (recipient_old j (shortTable le tab) p))

def swap (p : P.PK) : Equiv.Perm (Index m Q h) :=
  if p ∈ List.ofFn (prior j (shortTable le tab)) then
    Equiv.swap (ordinal le m h (recipient j (shortTable le tab) p)) (recipient (Collect.slot le j) tab p)
  else Equiv.refl _

def reorder (b : Index m Q h) : Index m Q h :=
  swap le j tab (allKeys tab b) b

theorem reorder_key (b : Index m Q h) : allKeys tab (reorder le j tab b) = allKeys tab b := by
  unfold reorder swap
  split
  · rename_i mem
    rw [Equiv.swap_apply_def]
    split
    · exact recipient_eq (Collect.slot le j) tab (mem_large le j tab mem)
    split
    · rw [key_ordinal]
      exact recipient_eq _ _ mem
    rfl
  rfl

theorem twice : Function.Involutive (reorder le j tab) := by
  intro b
  change swap le j tab (allKeys tab (reorder le j tab b)) (reorder le j tab b) = b
  rw [reorder_key]
  unfold reorder swap
  split
  · exact Equiv.swap_apply_self _ _ _
  rfl

def route : Index m q h ↪ Index m Q h :=
  (ordinal le m h).trans ⟨reorder le j tab,(twice le j tab).injective⟩

theorem route_recipient (mem : p ∈ List.ofFn (prior j (shortTable le tab))) :
    route le j tab (recipient j (shortTable le tab) p) = recipient (Collect.slot le j) tab p := by
  change reorder le j tab (ordinal le m h (recipient j (shortTable le tab) p)) = _
  rw [reorder,key_ordinal,recipient_eq _ _ mem,swap,ite_eq_left mem,Equiv.swap_apply_left]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Padding
