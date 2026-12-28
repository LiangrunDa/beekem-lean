module

public import Proofs.BeeKEM.Security.PhasePrivateWindowSamplerProfileOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

open Pack.Meter (Routine)

namespace Sampler

namespace Profile

open Lottery.Retry (hits misses failed)
open Finset
open Tally (yes portion margin distance)
open scoped ENNReal

variable {w n d e : Nat}

variable {α : Type} [Fintype α]

namespace Shift

namespace Matching

variable (P Q : α → Nat)

def Dominates (w d a b : Nat) : Prop :=
  ∀ t, d*t < w → t+a < w →
    (yes (below P t)).card ≤ (yes (below Q (t+a))).card + b

def Respects (w d a : Nat) (π : Equiv.Perm α) (E : Finset α) : Prop :=
  ∀ u, u ∉ E → d * P u < w → P u + a < w → Q (π u) ≤ P u + a

theorem canonical {a b : Nat} (h : Dominates P Q w d a b) :
    Respects P Q w d a (pair P Q b) (skipped P b) := by
  intro u ok low up
  let i := (order P).symm u
  have le : b ≤ i.val := le_of_not_gt fun bad ↦ ok (mem_filter.mpr ⟨mem_univ _,bad⟩)
  have fst : i.val < (yes (below P (P u))).card :=
    (rank P i (P u)).mpr (by simp [i])
  have snd := fst.trans_le (h (P u) low up)
  apply (rank Q (moveBack _ b i) (P u+a)).mp
  rw [position i le]
  omega

theorem dominates {a b : Nat} {π : Equiv.Perm α} {E : Finset α} (he : E.card ≤ b)
    (h : Respects P Q w d a π E) : Dominates P Q w d a b := by
  classical
  intro t ht ha
  apply card_le_card_sdiff_add_card.trans
  apply Nat.add_le_add _ he
  apply card_le_card_of_injOn π _ π.injective.injOn
  intro u hu
  obtain ⟨mem,no⟩ := mem_sdiff.mp hu
  have le : P u ≤ t := of_decide_eq_true (mem_filter.mp mem).2
  have la := Nat.add_le_add_right le a
  have step := h u no ((Nat.mul_le_mul_left d le).trans_lt ht) (la.trans_lt ha)
  exact mem_filter.mpr ⟨mem_univ _,decide_eq_true (step.trans la)⟩

theorem iff_pair (w d a b : Nat) : Dominates P Q w d a b ↔
    ∃ (π : Equiv.Perm α) (E : Finset α), E.card ≤ b ∧ Respects P Q w d a π E :=
  ⟨fun h ↦ ⟨_,_,few P b,canonical P Q h⟩,fun ⟨_,_,he,h⟩ ↦ dominates P Q he h⟩

theorem fits_iff {R : Nat → Bool → α → Bool} {T : Bool → α → Nat}
    (hw : 0 < w) (hd : 0 < d)
    (eqv : ∀ t, t < w → R t = fun b ↦ below (T b) t) (e z i : Nat) (v : Bool) :
    Fits R w d e z i v ↔ ∃ (a : Nat) (π : Equiv.Perm α) (E : Finset α),
      z^i * charge (Fintype.card α) w (d*e) a E.card ≤ Fintype.card α * w ∧
      Respects (T v) (T (!v)) w d a π E := by
  constructor
  · rintro ⟨a,b,fee,h⟩
    have dom : Dominates (T v) (T (!v)) w d a b := by
      intro t ht ha
      simpa only [eqv t (((lt_limit hw hd t).mpr ht).trans_le (limit_le hw d)),eqv (t+a) ha] using h t ht ha
    refine ⟨a,_,_,?_,canonical _ _ dom⟩
    exact (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_right _ (few (T v) b)) _)).trans fee
  rintro ⟨a,π,E,fee,h⟩
  refine ⟨a,E.card,fee,fun t ht ha ↦ ?_⟩
  rw [eqv t (((lt_limit hw hd t).mpr ht).trans_le (limit_le hw d)),eqv (t+a) ha]
  exact dominates _ _ le_rfl h t ht ha

end Matching

end Shift

end Profile

end Sampler

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
