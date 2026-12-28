module

public import Proofs.BeeKEMVariants.D1.Tables.SpacePatch
public import Proofs.BeeKEMVariants.D1.Tables.SpaceDAG

@[expose] public section

namespace BeeKEMVariants.Dynamic.Space

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1

variable {Q M n : ℕ} {P S W A : Type} (tr : Stage.Trace Q M P S W A)

open Heap Birth Stage Roster D1Traverse
variable {i j l k : ℕ} {x : Fin M} {q : Fin Q} {s : View}

theorem rotations_eq (n : ℕ) (s : View) :
    (∑ i ∈ s, ((tr.base n).state.hist.event i).row.isSome.toNat) = (alive tr n s).card := by
  have test (a : Bool) : a.toNat = if a then 1 else 0 := by cases a <;> rfl
  simp only [test,Finset.sum_boole,Nat.cast_id,alive]

theorem public_rows (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen) :
    fragments tr n s = parentsCount tr n s + 2*(alive tr n s).card := by
  rw [fragments_eq tr le sub,← Finset.mul_sum,rotations_eq]
  rfl

theorem public_bound (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen) :
    parentsCount tr n s ≤ ∑ i ∈ s, fee (tr.base n).state.hist ((tr.base n).book i).n i ∧
    parentsCount tr n s ≤ s.card * (M-1) ∧ (alive tr n s).card ≤ s.card := by
  refine ⟨Finset.sum_le_sum fun i hi ↦ dirty_fee tr le (sub hi),?_,
    Finset.card_le_card (Finset.filter_subset _ _)⟩
  apply (Finset.sum_le_sum (s := s) (g := fun _ ↦ M-1) ?_).trans
  · simp
  intro i h
  obtain ⟨_,_,bound,size⟩ := dirty_in tr le (sub h)
  exact size.trans (Nat.sub_le_sub_right bound _)

def materialBits (d u K B : ℕ) := d*(3*K + 2*B) + u*(2*K + B)

theorem material_eq (d u K B : ℕ) :
    materialBits d u K B = (d+u)*K + (2*d+u)*(K+B) := by
  unfold materialBits
  ring

theorem public_size (le : n ≤ Q) (sub : s ⊆ (tr.base n).state.hist.seen)
    {p : D1Wire.Code P} {b : D1Wire.Code W}
    (valid : ∀ q, D1Wire.Valid p b (D1Wire.data tr q)) :
    encoded tr n s p b =
      materialBits (parentsCount tr n s) (alive tr n s).card p.width b.width := by
  rw [encoded_eq tr le sub valid]
  unfold D1Wire.payload materialBits parentsCount
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,rotations_eq]

open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

theorem actual_size {F : ℕ → Suite} {bits : ℕ → ℕ} {R : Setup F bits} {z : ℕ}
    (run : Trace Q M (F z).PK (F z).SK (Bits (bits z)) A)
    {X : Embedding.Draws R z (Q*(M+1))} {p : D1Wire.Code (F z).PK}
    (le : n ≤ Q) (sub : s ⊆ (run.base n).state.hist.seen)
    (honest : run.lane = Recover.lane R z X)
    (ok : ∀ v : Seed R z, p.ok (generate R z v).1) :
    encoded run n s p (D1Wire.words (bits z)) =
      materialBits (parentsCount run n s) (alive run n s).card p.width (bits z) :=
  public_size run le sub (D1Wire.valid_generated run honest ok)

end BeeKEMVariants.Dynamic.Space
