module

public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Nat.Choose.Bounds
public import Proofs.BeeKEM.Security.PhaseCostPruneFilteredBlendFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD

open Peel (Active bit)
open Blend (pick)

section Dimension

variable {α X : Type} [DecidableEq α] [Fintype α] {d n : Nat}
    {allow : α → Prop} {read : X → α → Bool} {pool : Set X}

def Independent (allow : α → Prop) (read : X → α → Bool) (pool : Set X)
    (s : Finset α) : Prop :=
  (∀ c ∈ s, allow c) ∧
    ∀ u ⊆ s, ∃ x ∈ pool, ∀ c ∈ s, read x c = true ↔ c ∈ u

def Dimension (allow : α → Prop) (read : X → α → Bool) (pool : Set X)
    (d : Nat) : Prop :=
  ∀ s : Finset α, Independent allow read pool s → s.card ≤ d

def bound (a d : Nat) := (d+1)*(a+1)^d

theorem bound_pos (a d : Nat) : 0 < bound a d := by unfold bound; positivity

theorem sauer {T : Finset (Finset α)} (h : ∀ s, T.Shatters s → s.card ≤ d) :
    T.card ≤ bound (Fintype.card α) d := by
  have le : T.vcDim ≤ d := Finset.sup_le fun s hs ↦ h s (Finset.mem_shatterer.mp hs)
  refine (Finset.card_le_card_shatterer T).trans (Finset.card_shatterer_le_sum_vcDim.trans ?_)
  calc
    _ ≤ ∑ _i ∈ Finset.Iic T.vcDim, (Fintype.card α+1)^d := by
      refine Finset.sum_le_sum fun i hi ↦ (Nat.choose_le_pow _ _).trans ?_
      exact (Nat.pow_le_pow_left (Nat.le_succ _) _).trans
        (Nat.pow_le_pow_right (Nat.succ_pos _) ((Finset.mem_Iic.mp hi).trans le))
    _ ≤ bound (Fintype.card α) d := by
      simp only [Finset.sum_const,Nat.card_Iic,smul_eq_mul,bound]
      exact Nat.mul_le_mul_right _ (Nat.succ_le_succ le)

def signature (hot : α → Bool) (read : X → α → Bool) (x : X) : Finset α :=
  Finset.univ.filter fun c ↦ hot c && read x c

theorem induced {hot : α → Bool} (sub : ∀ c, hot c = true → allow c)
    {Y : Fin n → X} {I : Finset (Fin n)} (on : ∀ i ∈ I, Y i ∈ pool)
    {s : Finset α} (hit : (I.image (fun i ↦ signature hot read (Y i))).Shatters s) :
    Independent allow read pool s := by
  have live : ∀ c ∈ s, hot c = true := by
    obtain ⟨t,mem,le⟩ := hit.exists_superset
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    exact fun c hc ↦ ((Bool.and_eq_true ..).mp (Finset.mem_filter.mp (le hc)).2).1
  refine ⟨fun c hc ↦ sub _ (live c hc),?_⟩
  intro u hu
  obtain ⟨t,mem,eq⟩ := hit hu
  obtain ⟨i,yes,rfl⟩ := Finset.mem_image.mp mem
  refine ⟨Y i,on _ yes,?_⟩
  intro c hc
  rw [← eq]
  simp [signature,hc,live c hc]

theorem Dimension.card {hot : α → Bool} {Y : Fin n → X} {I : Finset (Fin n)}
    (ok : Dimension allow read pool d) (sub : ∀ c, hot c = true → allow c)
    (on : ∀ i ∈ I, Y i ∈ pool) :
    (I.image (fun i ↦ signature hot read (Y i))).card ≤ bound (Fintype.card α) d :=
  sauer fun s hit ↦ ok s (induced sub on hit)

end Dimension

section Growth

variable {α X : Type} [DecidableEq α] [Fintype α] {B d n : Nat}
    {allow : α → Prop} {read : X → α → Bool} {pool : Set X}

def Growth (allow : α → Prop) (read : X → α → Bool) (pool : Set X) (B : Nat) : Prop :=
  ∀ T : Finset (Finset α), (∀ s ∈ T, Independent allow read pool s) → T.card ≤ B

theorem Growth.card {hot : α → Bool} {Y : Fin n → X} {I : Finset (Fin n)}
    (ok : Growth allow read pool B) (sub : ∀ c, hot c = true → allow c)
    (on : ∀ i ∈ I, Y i ∈ pool) :
    (I.image (fun i ↦ signature hot read (Y i))).card ≤ B :=
  (Finset.card_le_card_shatterer _).trans
    (ok _ fun _ h ↦ induced sub on (Finset.mem_shatterer.mp h))

theorem Dimension.growth (ok : Dimension allow read pool d) :
    Growth allow read pool (bound (Fintype.card α) d) := by
  intro T each
  apply sauer
  intro s shat
  obtain ⟨t,mem,le⟩ := shat.exists_superset
  exact (Finset.card_le_card le).trans (ok t (each _ mem))

omit [DecidableEq α] [Fintype α] in
theorem Growth.mono (ok : Growth allow read pool B) {C : Nat} (h : B ≤ C) :
    Growth allow read pool C :=
  fun T all ↦ (ok T all).trans h

end Growth

section Majority

variable {α : Type} [DecidableEq α] {B n : Nat}

def same (g : Fin n → α) (i : Fin n) : Active n :=
  fun j ↦ decide (g j = g i)

def best (a : Active n) (g : Fin n → α) : List (Fin n) → Active n
  | [] => fun _ ↦ false
  | i::is => pick a (same g i) (best a g is)

theorem alike (a : Active n) (g : Fin n → α) (xs : List (Fin n)) {i j : Fin n}
    (hi : best a g xs i = true) (hj : best a g xs j = true) : g i = g j := by
  induction xs with
  | nil => contradiction
  | cons v vs ih =>
    simp only [best,pick] at hi hj
    by_cases h : Blend.count a (same g v) ≤ Blend.count a (best a g vs)
    · rw [ite_eq_left h] at hi hj
      exact ih hi hj
    rw [ite_eq_right h] at hi hj
    simp only [same,decide_eq_true_eq] at hi hj
    exact hi.trans hj.symm

theorem at_least (a : Active n) (g : Fin n → α) (xs : List (Fin n))
    (i : Fin n) (h : i ∈ xs) :
    Blend.count a (same g i) ≤ Blend.count a (best a g xs) := by
  induction xs with
  | nil => contradiction
  | cons v vs ih =>
    rw [best,Blend.count_pick]
    rcases List.mem_cons.mp h with rfl|tail
    · exact le_max_left _ _
    exact (ih tail).trans (le_max_right _ _)

def support (a : Active n) := Finset.univ.filter fun i ↦ a i = true

theorem support_card (a : Active n) : (support a).card = Peel.size a := by
  simp only [support,Finset.card_filter,Peel.size,bit]

theorem follows {a x : Active n} (sub : ∀ i, x i = true → a i = true) (g : Fin n → α)
    (small : ((support x).image g).card ≤ B) :
    Peel.size x ≤ B * Blend.count a (best a g (List.finRange n)) := by
  rw [← support_card,Finset.card_eq_sum_card_image g]
  refine le_trans (b := ∑ _j ∈ (support x).image g, Blend.count a (best a g (List.finRange n))) ?_ ?_
  · apply Finset.sum_le_sum
    intro c mem
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp mem
    refine le_trans ?_ (at_least a g _ i (List.mem_finRange i))
    unfold Blend.count
    rw [← support_card]
    apply Finset.card_le_card
    intro j hit
    obtain ⟨jx,eq⟩ := Finset.mem_filter.mp hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Bool.and_eq_true ..).mpr ⟨sub j (Finset.mem_filter.mp jx).2,decide_eq_true eq⟩⟩
  rw [Finset.sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ small

end Majority

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Filtered.VCD
