module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFixAll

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

namespace Library

variable (D E : Library m q)

def append : Library m q where
  size z := D.size z + E.size z
  poly := D.poly.add E.poly
  entry z j := Sum.elim (D.entry z) (E.entry z) (finSumFinEquiv.symm j)

theorem append_iff (d : Target.Selectors m q) (z k t) :
    (D.append E).serves d z k t ↔ D.serves d z k t ∨ E.serves d z k t := by
  constructor
  · rintro ⟨j,yes⟩
    change Storage.Matches (Sum.elim (D.entry z) (E.entry z) (finSumFinEquiv.symm j)) _ _ _ at yes
    cases eq : finSumFinEquiv.symm j with
    | inl u => rw [eq] at yes; exact Or.inl ⟨u,yes⟩
    | inr v => rw [eq] at yes; exact Or.inr ⟨v,yes⟩
  rintro (⟨u,yes⟩|⟨v,yes⟩)
  · exact ⟨finSumFinEquiv (.inl u),by simpa only [append,Equiv.symm_apply_apply,Sum.elim_inl] using yes⟩
  exact ⟨finSumFinEquiv (.inr v),by simpa only [append,Equiv.symm_apply_apply,Sum.elim_inr] using yes⟩

theorem joint (d : Target.Selectors m q) (z k t) :
    (D.append E).missed d z k t ↔ D.missed d z k t ∧ E.missed d z k t := by
  simp only [missed,append_iff]
  tauto

end Library

theorem Remainder.and {d : Target.Selectors m q} {e u : PublicEvent m}
    (first : Remainder d e) (second : Remainder d u) :
    Remainder d (fun z k t ↦ e z k t ∧ u z k t) := by
  obtain ⟨D,yes⟩ := first
  obtain ⟨E,ok⟩ := second
  exact ⟨D.append E,fun z k t log ↦
    (D.joint E d z k t).trans (and_congr (yes z k t log) (ok z k t log))⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
