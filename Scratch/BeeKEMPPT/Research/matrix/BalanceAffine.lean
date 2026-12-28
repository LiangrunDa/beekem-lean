import Scratch.BeeKEMPPT.Research.matrix.BalanceLoss
import Scratch.BeeKEMPPT.Research.matrix.AffineTransfer

noncomputable section
namespace Proofs.BeeKEM.Security.Balance
open Finset AffineFeature
open scoped BigOperators Classical

structure Public (n : ℕ) (U Ω C I P : Type) where
  l : U → C → Fin n → I → ℝ
  t : U → C → Fin n → P → I → ℝ
  δ : U → Fin n → Ω → C → I → ℝ

namespace Public
variable {n : ℕ} {U Ω C I P : Type} [Fintype P] (T : Public n U Ω C I P)

def z (y : U) (i : Fin n) (s : Ω) (q : C × Index I P) : ℝ :=
  coefficient (T.l y q.1 i) (T.t y q.1 i) (T.δ y i s q.1) q.2

def batch (y : U) (s : Fin n → Ω) (w : Fin n → ℝ) : Batch (Fin n) C I P :=
  ⟨T.l y, fun c i ↦ T.δ y i (s i) c, T.t y, w⟩

variable [Fintype C] [Fintype I]

def loss (y : U) (s : Fin n → Ω) := minimum (table (T.z y) s)

variable [NeZero n]

theorem loss_range (y : U) (s : Fin n → Ω) : 0 ≤ T.loss y s ∧ T.loss y s ≤ 1 :=
  minimum_range _

variable {D : ℝ} [Fintype Ω] [Nonempty Ω]

theorem fair (y : U) {J : Fin n → Type} [∀ i, Fintype (J i)] (M : ∀ i, Modes Ω (J i))
    (d : ∀ i, J i → C → I → ℝ)
    (hz : ∀ i s c j, T.δ y i s c j = ∑ a, (M i).chi a s * d i a c j)
    (hD : 1 ≤ D) (size : ∀ i, (Fintype.card (J i) : ℝ) ≤ D) :
    (𝔼 s, T.loss y s) ≤ rate n (Fintype.card C * Fintype.card I ^ (Fintype.card P+1)) D := by
  rw [← dimension, ← Fintype.card_prod]
  refine loss_bound (T.z y) hD (modes_control _ M
    (fun i q a ↦ coefficient (T.l y q.1 i) (T.t y q.1 i) (d i a q.1) q.2) ?_ hD size)
  intro i s q
  have eq : T.δ y i s q.1 = fun j ↦ ∑ a, (M i).chi a s * d i a q.1 j :=
    funext (hz i s q.1)
  rw [z, eq, same_support, Modes.sum]
  exact sum_congr rfl fun _ _ ↦ mul_comm _ _

variable {A F : Type} [Fintype A] [Fintype F] [Nonempty F]

theorem to_true (visible : A → U) (mark : A → Fin n → Ω) (plain : F → U)
    (u : A → I → ℝ) (B E : A → Prop)
    {J : F → Fin n → Type} [∀ f i, Fintype (J f i)] (M : ∀ f i, Modes Ω (J f i))
    (d : ∀ f i, J f i → C → I → ℝ)
    (hz : ∀ f i s c j, T.δ (plain f) i s c j = ∑ a, (M f i).chi a s * d f i a c j)
    (hD : 1 ≤ D) (size : ∀ f i, (Fintype.card (J f i) : ℝ) ≤ D)
    {ν : ℝ} (compare : (𝔼 a, T.loss (visible a) (mark a)) ≤
      (𝔼 f, 𝔼 s, T.loss (plain f) s) + ν)
    (honest : ∀ a, B a → ¬ E a → (T.batch (visible a) (mark a) 1).Honest (u a))
    {p : ℝ} (marginal : ∀ i, (𝔼 a, if B a ∧ (T.batch (visible a) (mark a) 1).Bad (u a) i
      then (1:ℝ) else 0) = p) :
    p ≤ rate n (Fintype.card C * Fintype.card I ^ (Fintype.card P+1)) D +
      ν + (𝔼 a, if E a then (1:ℝ) else 0) := by
  choose w hw hcost using fun a ↦ minimum_exists (table (T.z (visible a)) (mark a))
  let X := fun a ↦ T.batch (visible a) (mark a) (w a)
  have range (a : A) (i : Fin n) : 0 ≤ (X a).w i ∧ (X a).w i ≤ 1 :=
    ⟨(hw a).1.1 i, (hw a).1.2 i⟩
  have good (a : A) (ha : B a) (he : ¬ E a) : (X a).Balanced ∧ (X a).Honest (u a) :=
    ⟨fun c q ↦ (hw a).2 (c,q), fun c i _ ↦ honest a ha he c i zero_lt_one⟩
  have eq (a : A) : (X a).loss = T.loss (visible a) (mark a) := hcost a
  have hh := AffineFeature.transfer X u B E range good marginal
  simp_rw [eq] at hh
  have hfair := expect_le (univ_nonempty (α := F)) fun f _ ↦
    T.fair (plain f) (M f) (d f) (hz f) hD (size f)
  exact hh.trans (add_le_add_left (compare.trans (add_le_add_left hfair _)) _)

end Public
end Proofs.BeeKEM.Security.Balance
