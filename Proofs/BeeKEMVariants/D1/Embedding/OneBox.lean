module

public import Proofs.BeeKEMVariants.D1.Embedding.Tapes

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Embedding
open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

variable {B : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
variable {A : Type} (L : Program B (P z).PK (P z).SK (Bits (bits z)) A)

def mode (r real : Bool) := if real then low r else high r

def datum (real : Bool) (p : (P z).PK) (m : Bits (bits z)) (t : Seed S z) (u : Bits (bits z)) :=
  if real then BeeKEMVariants.xor m (S.key z ((P z).share p (KeyLaw.generate S z t).2)) else u

def payload (b : Fin B) (y : Work P bits z B) := message (primitive S z) (L.role b) (y b)

variable (y : Draws S z B) (b : Fin B) (r real : Bool) (p : (P z).PK)
    (t : Seed S z) (u : Bits (bits z))

theorem chosen_box :
    cipher (primitive S z) (L.role b) r p (draw S z (putTemp b r y (t,u)) b) (mode r real) =
    ((KeyLaw.generate S z t).1,datum S z real p (payload S z L b (draw S z y)) t u) := by
  cases real
  · rw [mode,ite_eq_right (by decide),cipher_high _ rfl]
    simp [datum,draw,putTemp,generate]
  rw [mode,ite_eq_left rfl,cipher_low _ rfl]
  simp [datum,draw,putTemp,generate,payload,message,primitive]

theorem other_box {i : Bool} (ne : i ≠ r) (w : Bits (bits z)) :
    cipher (primitive S z) (L.role b) i p (draw S z (putTemp b r y (t,u)) b) (mode r real) =
    cipher (primitive S z) (L.role b) i p
      (inject z (draw S z y) b r (KeyLaw.generate S z t).1 w b) (low r) := by
  have m : ∀ (v : MaterialAt P bits z),
      cipher (primitive S z) (L.role b) i p v (mode r real) =
      cipher (primitive S z) (L.role b) i p v (low r) := by
    intro v
    cases real
    · exact (cipher_other _ ne _).symm
    rfl
  rw [m]
  simp [cipher,draw,putTemp,generate,inject,replaceBox,ne,message]

theorem marked {d : Lane B (P z).PK (P z).SK (Bits (bits z))}
    (valid : ∀ q, (tree (primitive S z) L).edge r b d = .leaf q ∨
                  (tree (primitive S z) L).edge r b d = .fork q → (d q).1.pair.1 = p) :
    (visible (primitive S z) L).atSlot b
      (start d b (mode r real) (draw S z (putTemp b r y (t,u))))
      (start d b (low r) (inject z (draw S z y) b r (KeyLaw.generate S z t).1
        (datum S z real p (payload S z L b (draw S z y)) t u))) := by
  apply same_output
  · intro i hi
    simp [draw,putTemp,inject,hi.ne']
  · simp [draw,putTemp,inject,generate,replaceBox]
  · simp [draw,putTemp,inject,generate,replaceBox]
  · simp [draw,putTemp,inject,generate,replaceBox]
  refine packet_eq _ ?_ ?_
  · simp [draw,putTemp,inject,generate,replaceBox]
  intro i a ref
  by_cases eq : i = r
  · subst i
    rw [valid a ref, chosen_box]
    simp only [inject,Function.update_self,cipher,replaceBox]
  exact other_box S z L y b r real _ t u eq _

end BeeKEMVariants.Dynamic.Embedding
end
