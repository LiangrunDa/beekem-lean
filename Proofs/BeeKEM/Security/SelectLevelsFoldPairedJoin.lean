module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPairedMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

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

open Varying (height poly_height)
open Registration
open Phase.Private.Binary.Universal (freeze freeze_raw freeze_flex)
open Phase.Private.Window.Sampler.Bucket (half)
open Family.Policies

variable {r : Nat → Nat}

open Pinned (Schedule)
open Pinned.Ancestry (Tokens)
open Spot (component variation Score Additive)
open FinalTests (event)

open Forecast (expanded longer upper)
open Storage (Screens)
open Agreement

namespace ByRequest

open Phase.Private.Window
open Cost (Tick ViewBound scanBound scan_poly)
open Survives.Position (record)
open Survives.Focus (atSlot)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {s : Schedule q} {B : Policies.Rules m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

namespace Share

open Concentration Finset
open Attention (Law mass)
open Policies.Reach (Solo Entry Pool budget budget_poly)

variable (B C : Policies.Rules m q)

def combine (z k : Nat) (a : Fin (B.size z + C.size z)) : Reach.Entry (m z) (q z) :=
  Sum.elim (entry B z k) (entry C z k) (finSumFinEquiv.symm a)

def join : Policies.Rules m q where
  size z := B.size z + C.size z
  poly := B.poly.add C.poly
  entry z k a := (combine B C z k a).policy
  read z k a := (combine B C z k a).read
  fee := by
    obtain ⟨p,pp,first⟩ := B.fee
    obtain ⟨r,pr,second⟩ := C.fee
    refine ⟨_,pp.add pr,fun z k pos a ↦ ?_⟩
    unfold combine
    cases finSumFinEquiv.symm a with
    | inl i => exact fun t h w ↦ (first z k pos i t h w).trans (Nat.le_add_right _ _)
    | inr i => exact fun t h w ↦ (second z k pos i t h w).trans (Nat.le_add_left _ _)

theorem joined (x : Point (m z) (q z)) :
    (∃ a, pays z k (entry (join B C) z k a) x) ↔
      (∃ a, pays z k (entry B z k a) x) ∨ (∃ a, pays z k (entry C z k a) x) := by
  change (∃ a, pays z k (combine B C z k a) x) ↔ _
  unfold combine
  constructor
  · rintro ⟨a,yes⟩
    cases h : finSumFinEquiv.symm a with
    | inl i => rw [h] at yes; exact .inl ⟨i,yes⟩
    | inr i => rw [h] at yes; exact .inr ⟨i,yes⟩
  rintro (⟨i,yes⟩|⟨i,yes⟩)
  · refine ⟨finSumFinEquiv (.inl i),?_⟩
    rw [Equiv.symm_apply_apply]
    exact yes
  refine ⟨finSumFinEquiv (.inr i),?_⟩
  rw [Equiv.symm_apply_apply]
  exact yes

theorem missed_join (x : Point (m z) (q z)) :
    missedBy (join B C) z k x ↔ missedBy B z k x ∧ missedBy C z k x := by
  simp only [missedBy,joined]
  tauto

theorem Diffuse.sub {W : Law m} {u v : Event m q} (thin : Diffuse W u)
    (sub : ∀ z k x, v z k x → u z k x) : Diffuse W v :=
  ⟨fun z k x h ↦ thin.1 _ _ _ (sub z k x h),
    fun c ↦ (thin.2 c).mono fun z k _ ↦
      (weighted W q z (clipped q z k)).mono fun x h ↦ ⟨sub _ _ x h.1,h.2⟩⟩

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
