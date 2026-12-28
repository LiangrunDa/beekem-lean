module

public import Proofs.BeeKEMVariants.D1.Tables.SpacePrefix

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}

theorem freshValues (le : n ≤ Q) {v : Option S}
    (mem : v ∈ (D1Ring.full tr n x).map Prod.snd) :
    ∃ q : Fin Q, q.val < n ∧ ((tr.idx q).event (tr.cmd q)).bind Event.row = some x ∧
      v = some (tr.lane (member M q)).1.pair.2 := by
  induction n with
  | zero => simp [D1Ring.full_initial] at mem
  | succ n ih =>
    let q : Fin Q := ⟨n,le⟩
    have old (m : v ∈ (D1Ring.full tr n x).map Prod.snd) :
        ∃ q : Fin Q, q.val < n+1 ∧ ((tr.idx q).event (tr.cmd q)).bind Event.row = some x ∧
          v = some (tr.lane (member M q)).1.pair.2 := by
      obtain ⟨r,lt,h,z⟩ := ih (Nat.le_of_succ_le le) m
      exact ⟨r,Nat.lt_succ_of_lt lt,h,z⟩
    rw [D1Ring.full_step tr q] at mem
    split at mem
    · rename_i issued
      rw [List.map_cons,List.mem_cons] at mem
      exact mem.elim (fun eq ↦ ⟨q,Nat.lt_succ_self _,issued,eq⟩) old
    exact old mem

def secret (n k : ℕ) (x : Fin M) (i : ℕ) : Option S :=
  ((indexAt tr n k x).privateKeys.ring.cells i).bind Prod.snd

theorem slot_value (le : n ≤ Q) (lt : i < activeSlots tr n k x) :
    ∃ q : Fin Q, q.val < n ∧ ((tr.idx q).event (tr.cmd q)).bind Event.row = some x ∧
      secret tr n k x i = some (tr.lane (member M q)).1.pair.2 := by
  have pos : 0 < Q := by
    have bound := D1Ring.stream_history tr le x
    unfold activeSlots at lt
    omega
  have dist := D1Access.distinct le (D1Access.canonical_schedule tr n x) pos
  have ready := D1Access.steady tr (min k Q) x n le dist
  have valid : D1Ring.Valid (min k Q) (indexAt tr n k x).privateKeys.ring
      ((D1Ring.full tr n x).map Prod.snd) := by
    rw [indexAt,dite_eq_left pos]
    dsimp only [device,D1Access.localDevice,D1Access.positions]
    rw [ready.cells]
    exact D1Access.strip_valid (D1Ring.stream_ok tr (min k Q) le x).valid
  have width := (direct_index tr le k x).width
  obtain ⟨_,inside,eq⟩ := valid.slot_spec (lt.trans_eq width.symm)
  apply freshValues tr le
  rw [secret,eq,List.getElem?_eq_getElem inside]
  exact List.getElem_mem inside

theorem slot_empty (le : n ≤ Q) (over : activeSlots tr n k x ≤ i) :
    secret tr n k x i = none := by
  have absent := ((direct_index tr le k x).cells i).not.mpr (Nat.not_lt.mpr over)
  rw [secret,Option.not_isSome_iff_eq_none.mp absent]
  rfl

def secretBits (weight : S → ℕ) (n k : ℕ) (x : Fin M) :=
  ∑ i ∈ Finset.range (activeSlots tr n k x), (secret tr n k x i).elim 0 weight

def largest (weight : S → ℕ) :=
  (Finset.univ : Finset (Fin Q)).sup fun q ↦ weight (tr.lane (member M q)).1.pair.2

theorem secret_bits (le : n ≤ Q) (weight : S → ℕ) (k : ℕ) (x : Fin M) :
    secretBits tr weight n k x ≤ activeSlots tr n k x * largest tr weight := by
  apply (Finset.sum_le_sum (s := Finset.range (activeSlots tr n k x))
    (g := fun _ ↦ largest tr weight) ?_).trans
  · simp
  intro i h
  obtain ⟨q,_,_,eq⟩ := slot_value tr le (Finset.mem_range.mp h)
  rw [eq]
  exact Finset.le_sup (f := fun r ↦ weight (tr.lane (member M r)).1.pair.2)
    (Finset.mem_univ q)

theorem secrets_total (le : n ≤ Q) (weight : S → ℕ) (k : ℕ) :
    (∑ x, secretBits tr weight n k x) ≤ n * largest tr weight := by
  apply (Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦ secret_bits tr le weight k x)).trans
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ ((rings tr le k).1.trans (rings tr le k).2)

end BeeKEMVariants.Dynamic.Space

end
