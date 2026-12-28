module

public import Proofs.BeeKEM.Security.GuardLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated.Guard

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

variable {i : Slot q}

def read (u : Bool) (r : Earlier i) (side : Draw P q) (vs : Fin 2 → Version P)
    (a : Bool) (j : Entry q) : P.PK :=
  if a = u ∧ j = i.succ then (vs 0).focus
  else if a = !u ∧ j = early i r then readPeer (vs 0) r.val
  else key side a j

def give (side : Draw P q) (a : Bool) (p : P.PK) : Bool :=
  decide (p ∈ List.ofFn (key side a))

variable {K : Keys P} (u : Bool) (r : Earlier i) (x : Sample P i)

theorem read_eq (v : Valid K x.1.2) (a : Bool) :
    read u r x.1.2 (shown i x) a = key (world K u r x) a := by
  funext j
  rw [← world_eq u r x v, key, read]
  by_cases h : a = u
  · subst a
    have b : book (renew u r (splitAt K i x)) u =
        refreshSelf i (book x.1.2 u, (splitAt K i x).2.1) := by cases u <;> rfl
    rw [b]
    by_cases he : j = i.succ
    · subst j
      simp only [and_self, ↓reduceIte, refreshSelf, Function.update_self]
      rfl
    · simp [he, refreshSelf, key]
  · have eq : a = !u := by cases a <;> cases u <;> simp_all
    have b : book (renew u r (splitAt K i x)) (!u) =
        peer r (book x.1.2 (!u), (splitAt K i x).2.2) := by cases u <;> rfl
    rw [ite_eq_right (fun b ↦ h b.1), eq, b]
    by_cases he : j = early i r
    · subst j
      simp only [and_self, ↓reduceIte, peer, Function.update_self, peer_at]
      rfl
    · simp [he, peer, key]

theorem available (v : Valid K x.1.2) (a : Bool) (j : Entry q)
    (self : (a, j) ≠ (u, i.succ)) (other : (a, j) ≠ (!u, early i r)) :
    give x.1.2 a (key (world K u r x) a j) = true := by
  have ne : ¬ (a = u ∧ j = i.succ) := fun h ↦ self (Prod.ext h.1 h.2)
  have ne' : ¬ (a = !u ∧ j = early i r) := fun h ↦ other (Prod.ext h.1 h.2)
  rw [give, decide_eq_true_eq, ← read_eq u r x v a, read, ite_eq_right ne, ite_eq_right ne']
  exact List.mem_ofFn.mpr ⟨j, rfl⟩

theorem at_pool (v : Valid K x.1.2) :
    prefixOf (P := P) (read u r x.1.2 (shown i x) (!u)) i = peers (world K u r x) u i := by
  rw [read_eq u r x v]
  rfl

end Proofs.BeeKEM.Security.Live.Repeated.Guard
