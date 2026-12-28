module

public import Proofs.BeeKEMVariants.D1.Vault.Issued

@[expose] public section

namespace BeeKEMVariants.Dynamic.Vault
open Replay Controller

variable {B : ℕ} {P S W A : Type}

variable (π : Primitive P S W) (M : Actor B P S W A) (q : Fin B)
    (I : Fin B → W) (d : Lane B P S W)

theorem adjacent :
    Aligned π M q true (q.val+1) I d q.val I d where
  emit_eq := by intros; rfl
  keys := by intros; rfl
  values := by
    intro i ok
    unfold load
    split
    · cases word (M.role i) (d i).1.word with
      | none => trivial
      | some k =>
        intro r ne
        change (if r ∧ q.val+1 ≤ i.val then I i else k) =
          if r ∧ q.val ≤ i.val then I i else k
        by_cases h : r = true
        · have hi := ne.resolve_right (not_not.mpr h)
          have e : q.val+1 ≤ i.val ↔ q.val ≤ i.val := by omega
          simp only [e]
        simp [h]
    trivial

def line (t : ℕ) : ℝ :=
  if flag (result M t I π d).value.cells q true then verdict M t I π d else 0

theorem row :
    verdict M (q.val+1) I π d - verdict M q.val I π d =
      line π M q I d (q.val+1) - line π M q I d q.val := by
  rcases (adjacent π M q I d).all with along | closed
  · have eq := along B le_rfl
    change Along q true (result M (q.val+1) I π d) (result M q.val I π d) at eq
    unfold line verdict
    rw [eq.1,eq.2.2.flag q true,sub_self,sub_self]
  rw [line,line,ite_eq_left ((flag_iff ..).mpr closed.1),
    ite_eq_left ((flag_iff ..).mpr closed.2)]

end BeeKEMVariants.Dynamic.Vault
