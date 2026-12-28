import Mathlib.Combinatorics.SetFamily.Shatter
import Mathlib.Data.Fintype.Perm
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Basic.Real.Basic
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.NormNum

noncomputable section
namespace BeeKEM.Research.FreshProbability.Pajor

open Finset
open scoped BigOperators Classical

variable {α Ω : Type*} [Fintype α] [DecidableEq α]

def onLevel (n : ℕ) (f : Finset α → ℝ) : ℝ :=
  𝔼 I ∈ (univ : Finset α).powersetCard n, f I

def symmMean (f : Finset α → ℝ) (I : Finset α) : ℝ :=
  𝔼 π : Equiv.Perm α, f (π.finsetCongr I)

theorem symmMean_eq_of_card_eq (f : Finset α → ℝ) {I J : Finset α}
    (h : I.card = J.card) : symmMean f I = symmMean f J := by
  obtain ⟨π,hπ⟩ := Equiv.Perm.exists_map_finset_eq I J h
  change π.finsetCongr I = J at hπ
  subst J
  symm
  refine Fintype.expect_equiv (Equiv.mulRight π) _ _ fun σ => ?_
  change f ((π.finsetCongr.trans σ.finsetCongr) I) = f ((σ*π).finsetCongr I)
  rw [Equiv.finsetCongr_trans,Equiv.Perm.mul_def]

theorem symmMean_eq_level (f : Finset α → ℝ) {n : ℕ} {I : Finset α} (hi : I.card = n) :
    symmMean f I = onLevel n f := by
  let L := (univ : Finset α).powersetCard n
  have hn : L.Nonempty := ⟨I,mem_powersetCard.mpr ⟨subset_univ _,hi⟩⟩
  calc
    _ = 𝔼 J ∈ L, symmMean f J := by
      rw [← expect_const hn (symmMean f I)]
      exact expect_congr rfl fun J hJ =>
        symmMean_eq_of_card_eq f (hi.trans (mem_powersetCard.mp hJ).2.symm)
    _ = 𝔼 π : Equiv.Perm α, 𝔼 J ∈ L, f (π.finsetCongr J) := expect_comm _ _ _
    _ = onLevel n f := by
      rw [← Fintype.expect_const (ι := Equiv.Perm α) (onLevel n f)]
      refine expect_congr rfl fun π _ => ?_
      exact expect_equiv π.finsetCongr (by simp [L,mem_powersetCard]) fun _ _ => rfl

theorem mean_symmMean (f : Finset α → ℝ) :
    (𝔼 I, symmMean f I) = 𝔼 I, f I := by
  unfold symmMean
  rw [expect_comm,← Fintype.expect_const (ι := Equiv.Perm α) (𝔼 I, f I)]
  refine expect_congr rfl fun π _ => ?_
  exact Fintype.expect_equiv π.finsetCongr _ f fun _ => rfl

def tail (α : Type*) [Fintype α] (n : ℕ) : ℝ :=
  𝔼 I : Finset α, if n ≤ I.card then (1:ℝ) else 0

theorem tail_mul_level_le_mean (f : Finset α → ℝ)
    (hp : ∀ I, 0 ≤ f I) (hm : Monotone f) (n : ℕ) :
    tail α n * onLevel n f ≤ 𝔼 I, f I := by
  rw [tail,expect_mul,← mean_symmMean f]
  refine expect_le_expect fun I _ => ?_
  by_cases ha : n ≤ I.card
  · obtain ⟨J,hJ⟩ := powersetCard_nonempty.mpr ha
    obtain ⟨hs,hc⟩ := mem_powersetCard.mp hJ
    rw [ite_eq_left ha,one_mul,← symmMean_eq_level f hc]
    exact expect_le_expect fun π _ => hm (map_subset_map.mpr hs)
  · rw [ite_eq_right ha,zero_mul]
    exact expect_nonneg fun _ _ => hp _

theorem two_mul_tail_ge_one (n : ℕ) (hn : 2*n ≤ Fintype.card α) :
    1 ≤ 2 * tail α n := by
  let g : Finset α → ℝ := fun I => if n ≤ I.card then 1 else 0
  let c : Equiv.Perm (Finset α) := ⟨fun I => Iᶜ,fun I => Iᶜ,compl_compl,compl_compl⟩
  have hc : (𝔼 I, g Iᶜ) = 𝔼 I, g I := Fintype.expect_equiv c _ g fun _ => rfl
  change 1 ≤ 2 * (𝔼 I, g I)
  rw [two_mul]
  have hpair : 1 ≤ 𝔼 I, (g I + g Iᶜ) := by
    refine le_expect univ_nonempty fun I _ => ?_
    simp only [g,card_compl]
    split_ifs <;> norm_num
    omega
  rw [expect_add_distrib,hc] at hpair
  exact hpair

theorem level_le_two_mul_mean (f : Finset α → ℝ)
    (hp : ∀ I, 0 ≤ f I) (hm : Monotone f) (n : ℕ) (hn : 2*n ≤ Fintype.card α) :
    onLevel n f ≤ 2 * 𝔼 I, f I := by
  have hp' : 0 ≤ onLevel n f := expect_nonneg fun _ _ => hp _
  have h := mul_le_mul_of_nonneg_right (two_mul_tail_ge_one n hn) hp'
  rw [one_mul,mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_left (tail_mul_level_le_mean f hp hm n) (by norm_num))

def loss (S : Finset (Finset α)) : ℝ :=
  1 - (S.card : ℝ) / (2:ℝ)^Fintype.card α

def miss (S : Finset (Finset α)) (I : Finset α) : ℝ :=
  if S.Shatters I then 0 else 1

omit [Fintype α] in
theorem miss_nonneg (S : Finset (Finset α)) (I : Finset α) : 0 ≤ miss S I := by
  unfold miss
  split <;> norm_num

omit [Fintype α] in
theorem mono_miss (S : Finset (Finset α)) : Monotone (miss S) := by
  intro I J hij
  by_cases h : S.Shatters J
  · simp [miss,h,h.mono_right hij]
  · unfold miss
    rw [ite_eq_right h]
    split <;> norm_num

theorem mean_miss_eq (S : Finset (Finset α)) : (𝔼 I, miss S I) = loss S.shatterer := by
  have h : ∀ I, miss S I = 1 - (if I ∈ S.shatterer then (1:ℝ) else 0) := by
    intro I
    by_cases h : S.Shatters I <;> simp [miss,h]
  simp_rw [h]
  rw [expect_sub_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,sum_boole,
    filter_mem_eq_inter,univ_inter]
  simp [loss,Fintype.card_finset]

theorem mean_miss_le (S : Finset (Finset α)) : (𝔼 I, miss S I) ≤ loss S := by
  rw [mean_miss_eq]
  exact sub_le_sub_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr S.card_le_card_shatterer)
    (pow_nonneg (by norm_num) _)) _

theorem tail_mul_miss_le (S : Finset (Finset α)) (n : ℕ) :
    tail α n * onLevel n (miss S) ≤ loss S :=
  (tail_mul_level_le_mean _ (miss_nonneg S) (mono_miss S) n).trans (mean_miss_le S)

theorem half_miss_le (S : Finset (Finset α)) (n : ℕ) (hn : 2*n ≤ Fintype.card α) :
    onLevel n (miss S) ≤ 2 * loss S :=
  (level_le_two_mul_mean _ (miss_nonneg S) (mono_miss S) n hn).trans
    (mul_le_mul_of_nonneg_left (mean_miss_le S) (by norm_num))

variable {B X : Type*} [Fintype B] [Fintype Ω]

variable {C : Type*}

def Exchangeable (ctx : Ω → C) (draw : Ω → α → X) : Prop :=
  ∀ (π : Equiv.Perm α) (test : C → (α → X) → ℝ),
    (𝔼 z, test (ctx z) (draw z ∘ π)) = 𝔼 z, test (ctx z) (draw z)

omit [DecidableEq α] [Fintype α] in
theorem exchangeable_of_perm (ctx : Ω → C) (draw : Ω → α → X)
    (h : ∀ π : Equiv.Perm α, ∃ τ : Equiv.Perm Ω,
      ∀ z, ctx (τ z) = ctx z ∧ draw (τ z) = draw z ∘ π) :
    Exchangeable ctx draw := by
  intro π test
  obtain ⟨τ,hτ⟩ := h π
  exact Fintype.expect_equiv τ _ _ fun z => by rw [(hτ z).1,(hτ z).2]

theorem exchangeable_iid [Fintype X] (c : C) :
    Exchangeable (fun _ : α → X => c) (fun z => z) := by
  apply exchangeable_of_perm
  intro π
  exact ⟨π.symm.arrowCongr (Equiv.refl X), fun _ => ⟨rfl,rfl⟩⟩

variable [DecidableEq B]

def batchMiss (R : C → (B → X) → (B → Bool) → Prop) (c : C) (x : B → X) : ℝ :=
  if ∀ b, R c x b then 0 else 1

def Projects (ctx : Ω → C) (draw : Ω → α → X) (S : Ω → Finset (Finset α))
    (R : C → (B → X) → (B → Bool) → Prop) : Prop :=
  ∀ z (j : B ↪ α), ∀ A ∈ S z, R (ctx z) (draw z ∘ j) (fun i => decide (j i ∈ A))

omit [Fintype α] [DecidableEq B] in
theorem extends_bits (S : Finset (Finset α)) (j : B ↪ α)
    (h : S.Shatters (univ.map j)) (b : B → Bool) :
    ∃ A ∈ S, (fun i => decide (j i ∈ A)) = b := by
  let T := univ.filter fun i => b i = true
  obtain ⟨A,hA,hcap⟩ := h ((map_subset_map (f := j)).mpr (subset_univ T))
  refine ⟨A,hA,?_⟩
  funext i
  have he : j i ∈ (univ.map j ∩ A) ↔ j i ∈ T.map j := by rw [hcap]
  simp only [mem_inter,mem_map',mem_univ,true_and,T,mem_filter] at he
  exact Bool.eq_iff_iff.mpr (by simpa using he)

omit [Fintype α] [Fintype Ω] in
theorem batchMiss_le_miss {ctx : Ω → C} {draw : Ω → α → X} {S : Ω → Finset (Finset α)}
    {R : C → (B → X) → (B → Bool) → Prop} (hp : Projects ctx draw S R)
    (z : Ω) (j : B ↪ α) :
    batchMiss R (ctx z) (draw z ∘ j) ≤ miss (S z) (univ.map j) := by
  by_cases hs : (S z).Shatters (univ.map j)
  · have hall : ∀ b, R (ctx z) (draw z ∘ j) b := by
      intro b
      obtain ⟨A,hA,rfl⟩ := extends_bits _ j hs b
      exact hp z j A hA
    simp [batchMiss,hall,miss,hs]
  · unfold batchMiss miss
    rw [ite_eq_right hs]
    split <;> norm_num

variable {ctx : Ω → C} {draw : Ω → α → X} {S : Ω → Finset (Finset α)}
    {R : C → (B → X) → (B → Bool) → Prop}

theorem batch_le_level (he : Exchangeable ctx draw) (hp : Projects ctx draw S R)
    (j : B ↪ α) :
    (𝔼 z, batchMiss R (ctx z) (draw z ∘ j)) ≤
      𝔼 z, onLevel (Fintype.card B) (miss (S z)) := by
  calc
    _ = 𝔼 π : Equiv.Perm α, 𝔼 z, batchMiss R (ctx z) ((draw z ∘ π) ∘ j) := by
      rw [← Fintype.expect_const (ι := Equiv.Perm α)
        (𝔼 z, batchMiss R (ctx z) (draw z ∘ j))]
      exact expect_congr rfl fun π _ => (he π (fun c x => batchMiss R c (x ∘ j))).symm
    _ ≤ 𝔼 π : Equiv.Perm α, 𝔼 z, miss (S z) (π.finsetCongr (univ.map j)) := by
      refine expect_le_expect fun π _ => expect_le_expect fun z _ => ?_
      rw [Equiv.finsetCongr_apply,map_map]
      exact batchMiss_le_miss hp z (j.trans π.toEmbedding)
    _ = _ := by
      rw [expect_comm]
      exact expect_congr rfl fun z _ => symmMean_eq_level (miss (S z))
        (show (univ.map j).card = Fintype.card B by simp)

theorem exchangeable_tail (he : Exchangeable ctx draw) (hp : Projects ctx draw S R)
    (j : B ↪ α) :
    tail α (Fintype.card B) * (𝔼 z, batchMiss R (ctx z) (draw z ∘ j)) ≤
      𝔼 z, loss (S z) := by
  have h0 : 0 ≤ tail α (Fintype.card B) := by
    refine expect_nonneg fun _ _ => ?_
    split <;> norm_num
  refine (mul_le_mul_of_nonneg_left (batch_le_level he hp j) h0).trans ?_
  rw [mul_expect]
  exact expect_le_expect fun z _ => tail_mul_miss_le (S z) _

theorem exchangeable_half (he : Exchangeable ctx draw) (hp : Projects ctx draw S R)
    (j : B ↪ α) (hn : 2 * Fintype.card B ≤ Fintype.card α) :
    (𝔼 z, batchMiss R (ctx z) (draw z ∘ j)) ≤ 2 * 𝔼 z, loss (S z) := by
  refine (batch_le_level he hp j).trans ?_
  rw [mul_expect]
  exact expect_le_expect fun z _ => half_miss_le (S z) _ hn

theorem expect_restrict_iid [Fintype X] [Nonempty X] (j : B ↪ α) (f : (B → X) → ℝ) :
    (𝔼 z : α → X, f (z ∘ j)) = 𝔼 x, f x := by
  let Y := {i : α // i ∉ Set.range j} → X
  let e : (α → X) ≃ (B → X) × Y :=
    (Equiv.piEquivPiSubtypeProd (fun i => i ∈ Set.range j) (fun _ => X)).trans
      (Equiv.prodCongr ((Equiv.ofInjective j j.injective).symm.arrowCongr (Equiv.refl X))
        (Equiv.refl _))
  calc
    _ = 𝔼 u : (B → X) × Y, f u.1 := Fintype.expect_equiv e _ _ fun _ => rfl
    _ = 𝔼 x : B → X, 𝔼 _ : Y, f x := by
      rw [← expect_product',univ_product_univ]
    _ = _ := by simp only [Fintype.expect_const]

def bitEquiv (α : Type*) [Fintype α] [DecidableEq α] : Finset α ≃ (α → Bool) where
  toFun A i := decide (i ∈ A)
  invFun b := univ.filter fun i => b i = true
  left_inv _ := by ext; simp
  right_inv _ := by funext; simp

def feasible (P : (α → Bool) → Prop) : Finset (Finset α) :=
  univ.filter fun A => P (bitEquiv α A)

theorem loss_feasible (P : (α → Bool) → Prop) :
    loss (feasible P) = 𝔼 b, if P b then (0:ℝ) else 1 := by
  calc
    _ = 𝔼 A : Finset α, (1 - if P (bitEquiv α A) then (1:ℝ) else 0) := by
      rw [expect_sub_distrib,Fintype.expect_const,Fintype.expect_eq_sum_div_card,sum_boole]
      simp [loss,feasible,Fintype.card_finset]
    _ = _ := Fintype.expect_equiv (bitEquiv α) _ _ fun A => by split <;> simp_all

theorem exchangeable_half_bits (he : Exchangeable ctx draw)
    (P : Ω → (α → Bool) → Prop)
    (hp : ∀ z (j : B ↪ α) b, P z b → R (ctx z) (draw z ∘ j) (b ∘ j))
    (j : B ↪ α) (hn : 2 * Fintype.card B ≤ Fintype.card α) :
    (𝔼 z, if ∀ b, R (ctx z) (draw z ∘ j) b then (0:ℝ) else 1) ≤
      2 * 𝔼 z, 𝔼 b, if P z b then (0:ℝ) else 1 := by
  have hproj : Projects ctx draw (fun z => feasible (P z)) R :=
    fun z k A hA => hp z k (bitEquiv α A) (mem_filter.mp hA).2
  simpa only [batchMiss,loss_feasible] using exchangeable_half he hproj j hn

theorem iid_half_bits [Fintype X] [Nonempty X]
    (P : (α → X) → (α → Bool) → Prop) (Q : (B → X) → (B → Bool) → Prop)
    (hp : ∀ z (j : B ↪ α) b, P z b → Q (z ∘ j) (b ∘ j))
    (hn : 2 * Fintype.card B ≤ Fintype.card α) :
    (𝔼 x, if ∀ b, Q x b then (0:ℝ) else 1) ≤
      2 * 𝔼 z, 𝔼 b, if P z b then (0:ℝ) else 1 := by
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card B ≤ Fintype.card α by omega)
  rw [← expect_restrict_iid j (fun x => if ∀ b, Q x b then (0:ℝ) else 1)]
  exact exchangeable_half_bits (R := fun _ => Q) (exchangeable_iid ()) P hp j hn

theorem shatters_iff_extends (P : (α → Bool) → Prop) (I : Finset α) :
    (feasible P).Shatters I ↔
      ∀ b : α → Bool, ∃ a, P a ∧ ∀ i ∈ I, a i = b i := by
  constructor
  · intro hs b
    obtain ⟨A,hA,hcap⟩ := hs (filter_subset (fun i => b i = true) I)
    refine ⟨bitEquiv α A,(mem_filter.mp hA).2,?_⟩
    intro i hi
    have he : i ∈ I ∩ A ↔ i ∈ I.filter (fun j => b j = true) := by rw [hcap]
    exact Bool.eq_iff_iff.mpr (by simpa [bitEquiv,hi] using he)
  · intro hs T hT
    obtain ⟨a,ha,hagree⟩ := hs (bitEquiv α T)
    refine ⟨(bitEquiv α).symm a,mem_filter.mpr ⟨mem_univ _,?_⟩,?_⟩
    · simpa using ha
    ext i
    by_cases hi : i ∈ I
    · have he := hagree i hi
      simpa [bitEquiv,hi] using congrArg (fun x : Bool => x = true) he
    · simp [hi,mt (@hT i) hi]

theorem uniform_half_bits (P : (α → Bool) → Prop) (n : ℕ) (hn : 2*n ≤ Fintype.card α) :
    (𝔼 I ∈ (univ : Finset α).powersetCard n,
      if ∀ b : α → Bool, ∃ a, P a ∧ ∀ i ∈ I, a i = b i then (0:ℝ) else 1) ≤
      2 * 𝔼 b, if P b then (0:ℝ) else 1 := by
  simpa only [onLevel,miss,shatters_iff_extends,loss_feasible] using half_miss_le (feasible P) n hn

end BeeKEM.Research.FreshProbability.Pajor
