module

public import Proofs.BeeKEM.Security.SelectLevelsFoldChargeDuration

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (Program Programs clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Learning.Meter (Generator)

namespace Sampling

open Varying (height poly_height)
open Registration
open Attention (Law mass mass_mono Compares)
open RunBook.Repair (expense)

namespace Escape

open Folded
open RunBook (price history)
open RunBook.Repair (wrong)
open LeafChoice (exposed)

variable {W : Law m} {d : Target.Selectors m q} {p v : PublicEvent m}
    {R : Nat → Nat} {z k : Nat} {t : Transcript (User (m z))}

variable {B : Nat → Rules m q} {D : Nat → Source m q}

theorem Core.dichotomy (u : Core B D W d p) (a : Nat) :
    ∃ l, ∀ z ≥ l, ∀ k t, p z k t →
      (a+1)*(k+1) ≤ (d z).2.2.1.val ∨
      (a < (exposed t).card ∧ ∀ j ≤ a, ∀ b,
        a < (wrong ((B j).entry z k b) (Varying.positive q z) k (d z).2.2.1 t).card) := by
  obtain ⟨_,R,rise,hard⟩ := u
  obtain ⟨l,high⟩ := rise.2.2 (a+a)
  refine ⟨l,fun z hz k t yes ↦ ?_⟩
  have enough := high z hz
  have h := hard z k t yes
  by_cases many : a+1 ≤ (d z).2.2.1.val / (k+1)
  · exact .inl ((Nat.le_div_iff_mul_le (Nat.succ_pos k)).mp many)
  have few := Nat.le_of_lt_succ (not_le.mp many)
  right
  constructor
  · exact lt_of_not_ge fun le ↦ h.exposure.not_ge ((Nat.add_le_add le few).trans enough)
  intro j hj b
  have le := hj.trans ((Nat.le_add_right a a).trans enough)
  exact lt_of_not_ge fun small ↦ (h.errors le b).not_ge ((Nat.add_le_add small few).trans enough)

theorem Core.short (u : Core B D W d p) {c : Nat}
    (cap : ∀ z k t, p z k t → (exposed t).card ≤ c) (a : Nat) :
    ∃ l, ∀ z ≥ l, ∀ k t, p z k t →
      (a+1)*(k+1) ≤ (history (exposed t) (d z).2.2.1 t).card ∧
      (a+1)*(k+1) ≤ (d z).2.2.1.val := by
  obtain ⟨_,R,rise,hard⟩ := u
  obtain ⟨l,high⟩ := rise.2.2 (c+a)
  exact ⟨l,fun z hz k t yes ↦ (hard z k t yes).duration
    ((Nat.add_le_add_right (cap z k t yes) a).trans (high z hz))⟩

theorem Core.bounded (u : Core B D W d p) {c : Nat} (cap : ∀ z, m z ≤ c) (a : Nat) :
    ∃ l, ∀ z ≥ l, ∀ k t, p z k t → (a+1)*(k+1) ≤ (d z).2.2.1.val := by
  have few (z k t) (_ : p z k t) : (exposed t).card ≤ c+1 := by
    refine (Finset.card_le_univ _).trans ?_
    simpa only [User,Fintype.card_fin] using Nat.succ_le_succ (cap z)
  obtain ⟨l,ok⟩ := u.short few a
  exact ⟨l,fun z hz k t mem ↦ (ok z hz k t mem).2⟩

end Escape

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
