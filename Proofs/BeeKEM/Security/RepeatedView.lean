module

public import Proofs.BeeKEM.Security.RepeatedRefresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

def readPeer (v : Version P) (j : Nat) : P.PK :=
  (v.boxes[j]?.map Prod.fst).getD v.focus

def readKeys (u : Bool) (i : Slot q) (x : Draw P q) (vs : Fin 2 → Version P)
    (a : Bool) (j : Entry q) : P.PK :=
  if a = u then if j = i.succ then (vs 0).focus else key x a j
  else if j.val < i.val + 1 then readPeer (vs 0) j.val else key x a j

def shown (i : Slot q) (x : Sample P i) : Fin 2 → Version P := versions x.1.1.2 x.2

variable {i : Slot q} (K : Keys P) (u : Bool) (x : Sample P i)

theorem peer_at (r : Earlier i) :
    readPeer (shown i x 0) r.val = (x.2 0).1.2 r := by
  unfold shown versions send readPeer
  rw [Batch.Pool.box_pack _ _ _ (show Fin (width i 0) from r)]
  rfl

theorem early_key (r : Earlier i) :
    key (overlay K u i x) (!u) (early i r) = (x.2 0).1.2 r := by
  rw [key, peer_book]
  simp only [refreshPeer, Batch.Pool.replaceHead, early, dite_eq_left r.isLt]
  rfl

theorem peer_table : peers (overlay K u i x) u i = (x.2 0).1.2 :=
  funext (early_key K u x)

theorem read_eq (a : Bool) :
    readKeys u i x.1.2 (shown i x) a = key (overlay K u i x) a := by
  funext j
  by_cases same : a = u
  · subst a
    rw [readKeys, ite_eq_left rfl, key, key, self_book]
    by_cases e : j = i.succ
    · subst j
      simp only [refreshSelf, Function.update_self]
      rfl
    · simp only [ite_eq_right e, refreshSelf, Function.update_of_ne e]
  · have e : a = !u := by cases a <;> cases u <;> simp_all
    rw [readKeys, ite_eq_right same, e, key, key, peer_book]
    by_cases lt : j.val < i.val+1
    · simp only [ite_eq_left lt, refreshPeer, Batch.Pool.replaceHead, dite_eq_left lt]
      exact peer_at x ⟨j, lt⟩
    · simp only [ite_eq_right lt, refreshPeer, Batch.Pool.replaceHead, dite_eq_right lt]

theorem other_row {a : Bool} {j : Slot q} (away : ¬ (a = u ∧ j = i)) :
    (book (overlay K u i x) a).2 j = (book x.1.2 a).2 j := by
  by_cases e : a = u
  · subst a
    simp only [self_book, refreshSelf, Function.update_of_ne (show j ≠ i from fun h ↦ away ⟨rfl, h⟩)]
  · have eq : a = !u := by cases a <;> cases u <;> simp_all
    rw [eq, peer_book]
    rfl

theorem other_leaf {a : Bool} {j : Slot q} (away : ¬ (a = u ∧ j = i))
    (later : ¬ (a ≠ u ∧ j < i)) :
    (book (overlay K u i x) a).1 j.succ = (book x.1.2 a).1 j.succ := by
  by_cases e : a = u
  · subst a
    have ne : j.succ ≠ i.succ := by
      intro h
      exact away ⟨rfl, Fin.succ_injective _ h⟩
    simp only [self_book, refreshSelf, Function.update_of_ne ne]
  · have ge : ¬ j < i := fun h ↦ later ⟨e, h⟩
    have eq : a = !u := by cases a <;> cases u <;> simp_all
    rw [eq, peer_book]
    have nge : ¬ j.succ.val < i.val + 1 := Nat.not_lt.mpr (Nat.succ_le_succ (not_lt.mp ge))
    simp only [refreshPeer, Batch.Pool.replaceHead, dite_eq_right nge]

theorem prior_self (j : Slot q) (lt : j < i) (r : Earlier j) :
    (book (overlay K u i x) u).1 (early j r) = (book x.1.2 u).1 (early j r) := by
  have ne : early j r ≠ i.succ := by
    intro h
    have e : r.val = i.val + 1 := congrArg Fin.val h
    have := r.isLt
    have hlt : j.val < i.val := lt
    omega
  simp only [self_book, refreshSelf, Function.update_of_ne ne]

end Proofs.BeeKEM.Security.Live.Repeated
