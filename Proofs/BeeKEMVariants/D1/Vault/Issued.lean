module

public import Proofs.BeeKEMVariants.D1.Vault.Compare

@[expose] public section

namespace BeeKEMVariants.Dynamic.Vault
open Replay Controller

variable {B : ℕ} {P S W A : Type}

variable {q : Fin B} {v : Store B W} {s : Bool}

theorem Script.empty (c : Script B S W A) (sk : Fin B → Option S) (h : v q = .empty) :
    ((c.execute v).run sk).value.cells q = .empty := by
  induction c generalizing v with
  | done => exact h
  | expose i _ ih => exact ih (sk i) h
  | ask i r _ ih =>
    apply ih
    unfold take
    by_cases eq : q = i
    · subst i
      simp [h]
    cases v i <;> simp [h,eq]

variable (π : Primitive P S W) (M : Actor B P S W A)
  (t : ℕ) (I : Fin B → W) (d : Lane B P S W)

def Live (q : Fin B) : Prop :=
  M.role q = .session ∧ M.live q (phase π M t I d q.val).value.app

theorem dormant (off : ¬Live π M t I d q) (n : ℕ) :
    (phase π M t I d n).value.cells q = .empty := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold phase
    rw [prefixAt]
    split
    · rename_i h
      let i : Fin B := ⟨n,h⟩
      let a := (phase π M t I d n).value
      let msg := word (M.role i) (d i).1.word
      let val := load t I i (M.live i a.app) msg
      have none : put a.cells i val q = .empty := by
        by_cases eq : q = i
        · subst q
          have hval : val = none := by
            have notLive : ¬(M.role i = .session ∧ M.live i a.app) := off
            unfold val load
            split
            · rename_i yes
              have hr : M.role i ≠ .session := fun hr ↦ notLive ⟨hr,yes⟩
              simp [msg,word,hr]
            rfl
          have ih' : a.cells i = .empty := ih
          simp [put,hval,ih']
        have ih' : a.cells q = .empty := ih
        unfold put
        cases a.cells i <;> cases val <;> simp [eq,ih']
      exact Script.empty (M.consume i a.app (emit π (M.role i)
        ((driver M t I).edge i a) i d)) (available (driver M t I) d i) none
    exact ih

theorem issue_of_used (h : used (result M t I π d).value.cells q s) :
    Live π M t I d q := by
  by_contra bad
  have never : (result M t I π d).value.cells q = .empty := dormant π M t I d bad B
  rw [used,never] at h
  contradiction

end BeeKEMVariants.Dynamic.Vault
