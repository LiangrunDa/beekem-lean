module

public import Proofs.BeeKEMVariants.D1.Vault.Joint

@[expose] public section

namespace BeeKEMVariants.Dynamic.Vault
open Replay Controller

variable {B : ℕ} {P S W A : Type}

open Controller.RootGate

variable (π : Primitive P S W) (M : Actor B P S W A) (q : Fin B)
  (I : Fin B → W) (d : Lane B P S W)

def rewriteWord : Lane B P S W :=
  Function.update d q ({ (d q).1 with word := I q }, (d q).2)

theorem load_shift (j : Fin B) (ok : Bool) :
    Compatible q false j
      (load (q.val+1) I j ok (word (M.role j) (d j).1.word))
      (load q.val (Function.update I q (d q).1.word) j ok
        (word (M.role j) (rewriteWord q I d j).1.word)) := by
  cases ok
  · trivial
  by_cases role : M.role j = .session
  · simp only [load,↓reduceIte,word,role,Option.map_some]
    intro r ne
    by_cases eq : j = q
    · subst j
      have h : r = true := by simp at ne; exact ne
      simp [h]
    have lt : q.val+1 ≤ j.val ↔ q.val ≤ j.val := by omega
    simp [lt,rewriteWord,eq]
  simp [word,role,load,Compatible]

theorem emit_shift (cover : (d q).2 = 2) (j : Fin B) (a : State B W A) :
    emit π (M.role j) ((driver M (q.val+1) I).edge j a) j d =
    emit π (M.role j) ((driver M (q.val+1) I).edge j a) j (rewriteWord q I d) := by
  have pub (i : Fin B) :
      (d i).1.pair.1 = (rewriteWord q I d i).1.pair.1 := by
    by_cases h : i = q <;> simp [rewriteWord,h]
  unfold emit
  apply packet_eq π (pub j)
  intro r i _
  rw [pub i]
  by_cases eq : j = q
  · subst j
    cases r <;> simp [cipher,rewriteWord,low,cover]
  simp [rewriteWord,eq]

theorem aligned_shift (cover : (d q).2 = 2) :
    Aligned π M q false (q.val+1) I d q.val
      (Function.update I q (d q).1.word) (rewriteWord q I d) where
  emit_eq := emit_shift π M q I d cover
  values := load_shift M q I d
  keys := by
    intro j
    funext i
    have same : (rewriteWord q I d i).1.pair.2 = (d i).1.pair.2 := by
      by_cases h : i = q <;> simp [rewriteWord,h]
    unfold available
    rw [same]
    rfl

theorem joint_shift (cover : (d q).2 = 2) :
    joint π (driver M (q.val+1) I) (target M q) d ↔
    joint π (driver M q.val (Function.update I q (d q).1.word))
      (target M q) (rewriteWord q I d) :=
  (aligned_shift π M q I d cover).equal

end BeeKEMVariants.Dynamic.Vault
