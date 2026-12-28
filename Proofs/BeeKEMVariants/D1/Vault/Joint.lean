module

public import Proofs.BeeKEMVariants.D1.Vault.Row
public import Proofs.BeeKEMVariants.D1.Simulation.RootGate

@[expose] public section

namespace BeeKEMVariants.Dynamic.Vault
open Replay Controller

variable {B : ℕ} {P S W A : Type}

open Controller.RootGate

variable (π : Primitive P S W) (M : Actor B P S W A) (q : Fin B)
    (t : ℕ) (I : Fin B → W) (d : Lane B P S W)

/-- This disjointness is required only in unmodified honest worlds.
It is supplied by the roster and wallet invariant for accepted challenges. -/
def Safe : Prop :=
  M.accept (result M t I π d).value.app →
    used (result M t I π d).value.cells q true →
    clean π (driver M t I) (target M q) d B

theorem joint_eq :
    joint π (driver M t I) (target M q) d ↔
      M.accept (result M t I π d).value.app ∧
      used (result M t I π d).value.cells q true ∧
      clean π (driver M t I) (target M q) d B := by
  constructor
  · rintro ⟨_,h,ok⟩
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    exact ⟨a,(flag_iff ..).mp b,ok⟩
  rintro ⟨a,b,ok⟩
  exact ⟨(issue_of_used π M t I d b).2,
    Bool.and_eq_true_iff.mpr ⟨a,(flag_iff ..).mpr b⟩,ok⟩

theorem honest (valid : Safe π M q t I d) :
    line π M q I d t = indicator π (driver M t I) (target M q) d := by
  have iff : joint π (driver M t I) (target M q) d ↔
      flag (result M t I π d).value.cells q true ∧ M.accept (result M t I π d).value.app := by
    rw [joint_eq, flag_iff]
    exact ⟨fun h ↦ ⟨h.2.1,h.1⟩,fun h ↦ ⟨h.2,h.1,valid h.2 h.1⟩⟩
  unfold line verdict indicator
  split_ifs <;> first | rfl | tauto

variable {π M q t I d} {u : ℕ} {J : Fin B → W} {e : Lane B P S W}

theorem paths (h : ∀ n ≤ B, Along q false (phase π M t I d n) (phase π M u J e n)) :
    ∀ n, table (tree π (driver M t I)) d n = table (tree π (driver M u J)) e n := by
  have edge (j : Fin B) (r : Bool) :
      (tree π (driver M t I)).edge r j d = (tree π (driver M u J)).edge r j e :=
    congrArg (fun a ↦ pointer M.role j r (M.request j a r)) (h j.val j.isLt.le).1
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [table,table]
    simp only [ih,edge]

theorem Aligned.equal (p : Aligned π M q false t I d u J e) :
    joint π (driver M t I) (target M q) d ↔
      joint π (driver M u J) (target M q) e := by
  rw [joint_eq,joint_eq]
  rcases p.all with h | bad
  · have eq : Along q false (result M t I π d) (result M u J π e) := h B le_rfl
    have same : clean π (driver M t I) (target M q) d B ↔
        clean π (driver M u J) (target M q) e B := by
      change Disjoint (table _ d B q) (result M t I π d).exposed ↔
        Disjoint (table _ e B q) (result M u J π e).exposed
      rw [paths h B,eq.2.1]
    rw [eq.1,same,← flag_iff,← flag_iff, eq.2.2.flag q true]
  have dead (v : Store B W) (h : used v q false) : ¬used v q true := by
    simp only [used] at *
    rw [h]
    simp
  simp only [dead _ bad.1,dead _ bad.2,false_and,and_false]

end BeeKEMVariants.Dynamic.Vault
