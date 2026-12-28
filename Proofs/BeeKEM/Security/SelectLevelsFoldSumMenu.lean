module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumPool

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

variable (pm : PolyBound m) (pq : PolyBound q) (D : Source m q)
    (d : Target.Selectors m q) (R : Nat) (W : Law m) (pl : PolyBound L)

noncomputable def base : Rules m q where
  size := width L
  poly := width_poly pl
  entry z k j := (D.item z k (draw D d R W L z k j)).policy
  read z k j := (D.item z k (draw D d R W L z k j)).read
  fee := by
    obtain ⟨u,pu,fast⟩ := D.fee
    exact ⟨u,pu,fun z k pos _ ↦ fast z k pos _⟩

noncomputable def menu := Folded.EditMenu.lift pm pq (base D d R W pl) R

def lost := (menu pm pq D d R W pl).gap d (Slice.clear d)

def exception : PublicEvent m := fun z k t ↦ lost pm pq D d R W pl z k t ∧ rich D d R L z k t

def residue : PublicEvent m := fun z k t ↦ lost pm pq D d R W pl z k t ∧ ¬rich D d R L z k t

theorem sub_rare (z k t) (yes : residue pm pq D d R W pl z k t) : rare D d R L z k t :=
  ⟨yes.1.1,lt_of_not_ge fun le ↦ yes.2 ⟨yes.1.1,le⟩⟩

theorem no_hit {z k : Nat} {t : Transcript (User (m z))}
    (miss : lost pm pq D d R W pl z k t) (j : Fin (width L z)) :
    draw D d R W L z k j ∉ hits D d R z k t := by
  obtain ⟨⟨pos,_,run,no,hit⟩,absent⟩ := miss
  have full := of_not_not fun bad ↦ no ((Folded.Threshold.overdue_iff d pos run).mpr ⟨hit,bad⟩)
  intro mem
  exact absent ((Folded.EditMenu.covers_iff pm pq (base D d R W pl) R d run hit).mpr
    ⟨full,j,(hits_iff D d R).mp mem⟩)

theorem error (z k : Nat) :
    (W z k).value (exception pm pq D d R W pl z k) ≤ ENNReal.ofReal (1 / (2:ℝ)^(z+1)) := by
  refine ((W z k).mono ?_).trans (choose_trial D d R W L z k).choose_spec
  exact fun _ yes ↦ ⟨yes.2,no_hit pm pq D d R W pl yes.1⟩

theorem small : UniformSmall (mass q W (exception pm pq D d R W pl)) :=
  ⟨_,Lottery.Retry.exponential,fun z k _ ↦ error pm pq D d R W pl z (clipped q z k)⟩

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
