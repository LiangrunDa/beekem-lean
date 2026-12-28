module

public import Proofs.BeeKEMVariants.D1.Controller.Marks
public import Proofs.BeeKEMVariants.D1.Machine.Edge

/-!
Replacing one component of an independent local seed table. The
position can be selected using earlier material, including the current
public key. The table being changed is sampled independently of it.
-/

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.Embedding
open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators

variable {B : ℕ} {κ W : Type}

abbrev Bucket (κ W : Type) := κ × W × (Bool → κ × W)
abbrev Bank (B : ℕ) (κ W : Type) := Fin B → Bucket κ W

def putKey (a : Fin B) (v : Bank B κ W) (x : κ) :=
  Function.update v a (x, (v a).2)

def putTemp (b : Fin B) (r : Bool) (v : Bank B κ W) (x : κ × W) :=
  Function.update v b ((v b).1,(v b).2.1,Function.update (v b).2.2 r x)

def keys (a : Fin B) : Equiv.Perm (Bank B κ W × κ) :=
  Function.Involutive.toPerm (fun p ↦ (putKey a p.1 p.2,(p.1 a).1)) (by
    rintro ⟨v,x⟩
    simp [putKey,Function.update_idem])

def temps (b : Fin B) (r : Bool) : Equiv.Perm (Bank B κ W × κ × W) :=
  Function.Involutive.toPerm (fun p ↦ (putTemp b r p.1 p.2,(p.1 b).2.2 r)) (by
    rintro ⟨v,x⟩
    simp [putTemp,Function.update_idem])

section
variable [Fintype κ] [Fintype W] [Nonempty κ] [Nonempty W]

omit [Nonempty W] in
theorem key_mean (a : Fin B) (f : Bank B κ W → ℝ) :
    (𝔼 v, f v) = 𝔼 x, 𝔼 v, f (putKey a v x) := by
  let t := keys (κ := κ) (W := W) a
  have h := Fintype.expect_equiv t (fun p ↦ f p.1) (fun p ↦ f (putKey a p.1 p.2))
    (fun p ↦ by change f p.1 = f (t (t p)).1; rw [show t (t p) = p from t.symm_apply_apply p])
  rw [expect_comm]
  simpa only [uniform_product,Fintype.expect_const] using h

theorem temp_mean (b : Fin B) (r : Bool) (f : Bank B κ W → ℝ) :
    (𝔼 v, f v) = 𝔼 v, 𝔼 x, 𝔼 u, f (putTemp b r v (x,u)) := by
  let t := temps (κ := κ) (W := W) b r
  have h := Fintype.expect_equiv t (fun p ↦ f (putTemp b r p.1 p.2)) (fun p ↦ f p.1)
    (fun _ ↦ rfl)
  simpa only [uniform_product,Fintype.expect_const] using h.symm

end

variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)

abbrev Raw := Bucket (Seed S z) (Bits (bits z))
abbrev MaterialAt (P : ℕ → Suite) (bits : ℕ → ℕ) (z : ℕ) := Material (P z).PK (P z).SK (Bits (bits z))
abbrev Draws (B : ℕ) := Coins B (Raw S z)
abbrev Work (P : ℕ → Suite) (bits : ℕ → ℕ) (z : ℕ) (B : ℕ) := Coins B (MaterialAt P bits z)

def primitive : Primitive (P z).PK (P z).SK (Bits (bits z)) where
  encode := S.e z
  pad p t := S.key z ((P z).share p t)
  xor := BeeKEMVariants.xor

def generate (u : Raw S z) : MaterialAt P bits z where
  pair := KeyLaw.generate S z u.1
  temp i := KeyLaw.generate S z (u.2.2 i).1
  word := u.2.1
  mask i := (u.2.2 i).2
  overrideBox _ := none

def draw (x : Draws S z B) : Work P bits z B := generate S z ∘ x

def supply (x : Work P bits z B) (q : Fin B) (p : (P z).PK) :=
  Function.update x q { x q with pair := (p, (x q).pair.2) }

def inject (y : Work P bits z B) (b : Fin B) (r : Bool)
    (p : (P z).PK) (w : Bits (bits z)) :=
  Function.update y b (replaceBox (y b) r (p,w))

theorem fake_eq (x : Draws S z B) (q : Fin B) (k : Seed S z) :
    supply z (draw S z x) q (KeyLaw.generate S z k).1 =
      Function.update (draw S z (putKey q x k)) q
        (changeKey (draw S z (putKey q x k) q) (draw S z x q).pair.2) := by
  funext i
  by_cases h : i = q
  · subst i
    simp [supply,draw,putKey,changeKey,generate]
  simp [supply,draw,putKey,h]

end BeeKEMVariants.Dynamic.Embedding
end
