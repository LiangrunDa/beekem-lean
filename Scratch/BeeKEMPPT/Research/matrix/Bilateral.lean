import Scratch.BeeKEMPPT.Research.matrix.JointRisk

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Bilateral
open Finset
open scoped BigOperators

variable {H U V : Type} {A : U → Type} {B : V → Type} {k K J : ℕ}

abbrev Prices {X : Type} (C : X → Type) {n : ℕ} (z : Fin n → X) :=
  ∀ i, C (z i)

abbrev Right (H : Type) (B : V → Type) (T : Fin k → V) := H × Prices B T
abbrev Left (H : Type) (A : U → Type) (L : Fin K → U) := H × Prices A L

abbrev Fee (H : Type) (A : U → Type) (B : V → Type) :=
  H → ∀ u, A u → ∀ v, B v → ℝ

variable (w : Fin k → ℝ) (W : Fee H A B)

def line (T : Fin k → V) (φ : Right H B T) (u : U) (a : A u) :=
  ∑ j, w j * W φ.1 u a (T j) (φ.2 j)

def checkLeft (T : Fin k → V) (φ : Right H B T) (u : U) :=
  min 2 (sInf (Set.range (line w W T φ u)))

def column (L : Fin K → U) (θ : Left H A L) (v : V) (b : B v) :=
  𝔼 i, W θ.1 (L i) (θ.2 i) v b

def cross (L : Fin K → U) (θ : Left H A L) (T : Fin k → V) (η : Prices B T) :=
  ∑ j, w j * column W L θ (T j) (η j)

def rightRaw (L : Fin K → U) (θ : Left H A L) (T : Fin k → V) :=
  sInf (Set.range (cross w W L θ T))

def checkRight (L : Fin K → U) (θ : Left H A L) (T : Fin k → V) :=
  min 2 (rightRaw w W L θ T)

def cost (L : Fin K → U) (θ : Left H A L) (R : Fin J → Fin k → V)
    (η : ∀ b, Prices B (R b)) :=
  𝔼 b, cross w W L θ (R b) (η b)

def Good : Prop := ∀ h u a v b, 0 ≤ W h u a v b

def Optimal (L : Fin K → U) (R : Fin J → Fin k → V) (θ : Left H A L) : Prop :=
  ∃ η, ∀ θ' η', cost w W L θ R η ≤ cost w W L θ' R η'

def Replies (L : Fin K → U) (θ : Left H A L) (p : ∀ v, B v) : Prop :=
  ∀ v b, column W L θ v (p v) ≤ column W L θ v b

theorem line_nonneg (hw : ∀ j, 0 ≤ w j) (good : Good W) (T : Fin k → V)
    (φ : Right H B T) (u : U) (a : A u) : 0 ≤ line w W T φ u a :=
  sum_nonneg fun j _ ↦ mul_nonneg (hw j) (good _ _ _ _ _)

theorem cross_nonneg (hw : ∀ j, 0 ≤ w j) (good : Good W) (L : Fin K → U)
    (θ : Left H A L) (T : Fin k → V) (η : Prices B T) : 0 ≤ cross w W L θ T η :=
  sum_nonneg fun j _ ↦ mul_nonneg (hw j) (expect_nonneg fun _ _ ↦ good _ _ _ _ _)

theorem checkLeft_range [∀ u, Nonempty (A u)] (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (T : Fin k → V) (φ : Right H B T) (u : U) : checkLeft w W T φ u ∈ Set.Icc 0 2 := by
  refine ⟨le_min (by norm_num) (le_csInf (Set.range_nonempty _) ?_), min_le_left _ _⟩
  rintro _ ⟨a,rfl⟩
  exact line_nonneg w W hw good T φ u a

theorem checkRight_range [∀ v, Nonempty (B v)] (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (L : Fin K → U) (θ : Left H A L) (T : Fin k → V) :
    checkRight w W L θ T ∈ Set.Icc 0 2 := by
  have : Nonempty (Prices B T) := ⟨fun j ↦ Classical.choice (inferInstance : Nonempty (B (T j)))⟩
  refine ⟨le_min (by norm_num) (le_csInf (Set.range_nonempty _) ?_), min_le_left _ _⟩
  rintro _ ⟨η,rfl⟩
  exact cross_nonneg w W hw good L θ T η

theorem left_le (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (T : Fin k → V) (φ : Right H B T) (u : U) (a : A u) :
    checkLeft w W T φ u ≤ line w W T φ u a := by
  refine (min_le_right _ _).trans (csInf_le ⟨0,?_⟩ (Set.mem_range_self a))
  rintro _ ⟨a',rfl⟩
  exact line_nonneg w W hw good T φ u a'

theorem raw_le (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (L : Fin K → U) (θ : Left H A L) (T : Fin k → V) (η : Prices B T) :
    rightRaw w W L θ T ≤ cross w W L θ T η := by
  refine csInf_le ⟨0,?_⟩ (Set.mem_range_self η)
  rintro _ ⟨η',rfl⟩
  exact cross_nonneg w W hw good L θ T η'

theorem replies_le (hw : ∀ j, 0 ≤ w j)
    (L : Fin K → U) (θ : Left H A L) (p : ∀ v, B v) (best : Replies W L θ p)
    (T : Fin k → V) :
    cross w W L θ T (fun j ↦ p (T j)) ≤ rightRaw w W L θ T := by
  refine le_csInf ⟨_, Set.mem_range_self (fun j ↦ p (T j))⟩ ?_
  rintro _ ⟨η,rfl⟩
  exact sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (best (T j) (η j)) (hw j)

theorem placed [NeZero K] (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (L : Fin K → U) (θ : Left H A L) (p : ∀ v, B v) (best : Replies W L θ p)
    (T : Fin k → V) :
    (𝔼 i, checkLeft w W T (θ.1, fun j ↦ p (T j)) (L i)) ≤ checkRight w W L θ T := by
  refine le_min (expect_le univ_nonempty fun _ _ ↦ min_le_left _ _) ?_
  refine (expect_le_expect fun i _ ↦
    left_le w W hw good T (θ.1, fun j ↦ p (T j)) (L i) (θ.2 i)).trans ?_
  refine le_trans ?_ (replies_le w W hw L θ p best T)
  simp only [line, cross, column, expect_sum_comm, mul_expect, le_refl]

theorem training [NeZero J] (hw : ∀ j, 0 ≤ w j) (good : Good W)
    (L : Fin K → U) (R : Fin J → Fin k → V) (θ : Left H A L) (best : Optimal w W L R θ)
    (θ' : Left H A L) (η' : ∀ b, Prices B (R b)) :
    (𝔼 b, checkRight w W L θ (R b)) ≤ min 2 (cost w W L θ' R η') := by
  obtain ⟨η,hη⟩ := best
  refine le_min (expect_le univ_nonempty fun _ _ ↦ min_le_left _ _) ?_
  refine le_trans ?_ (hη θ' η')
  exact expect_le_expect fun b _ ↦ (min_le_right _ _).trans (raw_le w W hw good L θ (R b) (η b))

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Scalar.Bilateral
