import Scratch.BeeKEMPPT.Research.global.ScalarResponse

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice

open Turing.MultiTapeTM
open IdealSecret PPT PPT.Frontier Cslib Cslib.Crypto Cslib.Probability
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {n b c : ℕ}

theorem index_inj : Function.Injective (index (n := n)) := by
  intro i j
  cases i <;> cases j <;> simp [index]
  exact Fin.ext

def splice (i : Addresses n) (w : Bits b × Bits c) (v : Bundle n b c) : Bundle n b c :=
  (Function.update v.1 i w.1, Function.update v.2.1 i w.2, v.2.2)

def step (i : ℕ) (dir : Bool) := if dir then i+1 else i

variable {R : ℕ → Suite} {bits copies : ℕ → ℕ}
    (S : Setup R bits) (H : ∀ z, Payload (R z) (copies z) (bits z))

def mixed (z : ℕ) (p : MessagePair Word) (l : ℕ) : Private (R z) (copies z) :=
  fun j => if l ≤ index j then unpack (setup S H) z p.msg₀ j else unpack (setup S H) z p.msg₁ j

variable {S} {W : Wire R} {C : PPT.Local} {z : ℕ}

theorem part_correct (ok : EncryptCorrect S W C) {w : Word}
    (hw : PPT.valid (setup S H) z w = true) (j : Addresses (copies z))
    (k : Bits (bits z)) (t : Bits (S.coins z).length) :
    C.encrypt (((z,part (bits z) (index j) w),List.ofFn k),List.ofFn t) =
      W.ct z ((R z).enc ((S.key z).symm k) (unpack (setup S H) z w j)
        ((S.coins z).run t).value) := by
  have he := part_message S H z (unpack (setup S H) z w) j
  rw [show message (setup S H) z (unpack (setup S H) z w) = w from beq_iff_eq.mp hw] at he
  rw [he]
  exact ok z _ _ _

theorem cell_correct (ok : EncryptCorrect S W C) (p : MessagePair Word)
    (h₀ : PPT.valid (setup S H) z p.msg₀ = true) (h₁ : PPT.valid (setup S H) z p.msg₁ = true)
    (i : Addresses (copies z)) (dir : Bool)
    (w : Bits (bits z) × Bits (S.coins z).length) (v : RowTape (copies := copies) S z)
    (j : Addresses (copies z)) :
    cell C z (bits z) (S.coins z).length (index i) p
      (C.encrypt (((z,part (bits z) (index i) (p.select dir)),List.ofFn w.1), List.ofFn w.2))
      (List.ofFn ((tapes (copies z) (bits z)).symm v.1))
      (List.ofFn ((tapes (copies z) (S.coins z).length).symm v.2.1)) (index j) =
    W.ct z ((envelope (S.key z) (fun u => ((S.coins z).run u).value)
      (mixed S H z p (step (index i) dir)) (splice i w v)).1 j) := by
  by_cases h : j = i
  · subst j
    cases dir
    · simp only [cell, ite_true, envelope, mixed, step, Bool.false_eq_true, ite_false, le_refl,
        splice, Function.update_self]
      exact part_correct H ok h₀ i _ _
    · simp only [cell, ite_true, envelope, mixed, step, Nat.not_succ_le_self, ite_false,
        splice, Function.update_self]
      exact part_correct H ok h₁ i _ _
  have hi := index_inj.ne h
  simp only [cell, ite_eq_right hi, part_tape, Equiv.apply_symm_apply, envelope, mixed, splice,
    Function.update_of_ne h]
  by_cases hle : index i ≤ index j
  · have e : step (index i) dir ≤ index j := by unfold step; split <;> omega
    rw [ite_eq_left e, ite_eq_left hle]
    exact part_correct H ok h₀ j _ _
  have e : ¬ step (index i) dir ≤ index j := by unfold step; split <;> omega
  rw [ite_eq_right e, ite_eq_right hle]
  exact part_correct H ok h₁ j _ _

theorem response_correct (ok : EncryptCorrect S W C) (p : MessagePair Word)
    (h₀ : PPT.valid (setup S H) z p.msg₀ = true) (h₁ : PPT.valid (setup S H) z p.msg₁ = true)
    (i : Addresses (copies z)) (dir : Bool)
    (w : Bits (bits z) × Bits (S.coins z).length) (v : RowTape (copies := copies) S z) :
    response C z (copies z) (bits z) (S.coins z).length (index i) p
      (C.encrypt (((z,part (bits z) (index i) (p.select dir)),List.ofFn w.1), List.ofFn w.2))
      (List.ofFn ((tapes (copies z) (bits z)).symm v.1))
      (List.ofFn ((tapes (copies z) (S.coins z).length).symm v.2.1))
      (List.ofFn ((vector (copies z) (bits z)).symm v.2.2)) =
    encWord S H W z (mixed S H z p (step (index i) dir)) (splice i w v) := by
  let y := envelope (S.key z) (fun u => ((S.coins z).run u).value)
    (mixed S H z p (step (index i) dir)) (splice i w v)
  unfold response
  change _ = frame (encList encBits (List.ofFn fun j => W.ct z (y.1 (finSuccEquiv (copies z) j))),
    List.ofFn ((vector (copies z) (bits z)).symm v.2.2))
  apply congrArg frame
  refine Prod.ext ?_ rfl
  apply congrArg (encList encBits)
  refine List.ext_getElem (by simp) ?_
  intro j h₁' h₂'
  have hj : j < copies z + 1 := by simpa using h₂'
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  simpa only [index_fin] using cell_correct H ok p h₀ h₁ i dir w v (finSuccEquiv _ ⟨j,hj⟩)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Slice
