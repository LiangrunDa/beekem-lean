module

public import Proofs.BeeKEM.Security.RepeatedDraw
public import Proofs.BeeKEM.Security.PoolRequests

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

abbrev User (m : Nat) := Fin (m+1)
abbrev Slot (q : Nat) := Fin (q+1)
abbrev Address (m q h : Nat) := User m ⊕ (Slot q × Fin h) ⊕ (Slot q × Fin h)
abbrev count (m q h : Nat) := m+1 + ((q+1)*h + (q+1)*h)
abbrev Index (m q h : Nat) := Fin (count m q h)

def code (m q h : Nat) : Address m q h ≃ Index m q h :=
  (Equiv.sumCongr (Equiv.refl (User m))
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)).trans finSumFinEquiv

def init (a : User m) : Address m q h := .inl a
def spare (i : Slot q) (j : Fin h) : Address m q h := .inr (.inl (i, j))
def focus (i : Slot q) (j : Fin h) : Address m q h := .inr (.inr (i, j))

def old (i : Slot q) : Address m q h → Prop
  | .inr (.inr (a, _)) => a < i
  | _ => True

def limit (i : Slot q) : Address m q h → Address m q h
  | .inr (.inr (a, l)) => if a < i then focus a l else init 0
  | s => s

theorem limit_old (i : Slot q) (s : Address m q h) : old i (limit i s) := by
  rcases s with a | ⟨a,l⟩ | ⟨a,l⟩
  · trivial
  · trivial
  · rw [limit]
    split
    · assumption
    · trivial

theorem limit_of_old (i : Slot q) {s : Address m q h} (valid : old i s) : limit i s = s := by
  rcases s with a | ⟨a,l⟩ | ⟨a,l⟩
  · rfl
  · rfl
  · exact ite_eq_left valid

abbrev Table (P : Suite) (m q h : Nat) := Address m q h → P.PK

def prior (i : Slot q) (tab : Table P m q h) (j : Index m q h) : P.PK :=
  tab (limit i ((code m q h).symm j))

def lookup (i : Slot q) (tab : Table P m q h) (p : P.PK) : Index m q h :=
  if hmem : p ∈ List.ofFn (prior i tab) then Batch.Pool.first (prior i tab) p hmem
  else code m q h (init 0)

theorem prior_mem {i : Slot q} {tab : Table P m q h} {s : Address m q h} (valid : old i s) :
    tab s ∈ List.ofFn (prior i tab) :=
  List.mem_ofFn.mpr ⟨code m q h s, by simp [prior, limit_of_old i valid]⟩

theorem lookup_eq (i : Slot q) (tab : Table P m q h) {p : P.PK}
    (mem : p ∈ List.ofFn (prior i tab)) : prior i tab (lookup i tab p) = p := by
  rw [lookup, dite_eq_left mem, Batch.Pool.first_eq (prior i tab) p mem]

def trim (i : Slot q) (j : Index m q h) : Index m q h :=
  code m q h (limit i ((code m q h).symm j))

theorem trim_prior (i : Slot q) (tab : Table P m q h) (j : Index m q h) :
    prior i tab (trim i j) = prior i tab j := by
  simp [prior, trim, limit_of_old _ (limit_old _ _)]

def recipient (i : Slot q) (tab : Table P m q h) (p : P.PK) : Index m q h :=
  trim i (lookup i tab p)

def allKeys (tab : Table P m q h) : Index m q h → P.PK :=
  fun j ↦ tab ((code m q h).symm j)

theorem recipient_old (i : Slot q) (tab : Table P m q h) (p : P.PK) :
    old i ((code m q h).symm (recipient i tab p)) := by
  simp only [recipient, trim, Equiv.symm_apply_apply]
  exact limit_old _ _

theorem recipient_eq (i : Slot q) (tab : Table P m q h) {p : P.PK}
    (mem : p ∈ List.ofFn (prior i tab)) : allKeys tab (recipient i tab p) = p := by
  simp only [allKeys, recipient, trim, Equiv.symm_apply_apply]
  exact lookup_eq i tab mem

end Proofs.BeeKEM.Security.Live.Wide
