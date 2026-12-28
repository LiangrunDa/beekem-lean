module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSumExtract
public import Proofs.BeeKEM.Security.SelectLevelsFoldReachAll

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

structure Source (m q : Nat → Nat) where
  samples : Nat → Nat → Type
  finite : ∀ z k, Fintype (samples z k)
  live : ∀ z k, Nonempty (samples z k)
  item : ∀ z k, samples z k → Reach.Entry (m z) (q z)
  fee : ∃ u, PolyBound u ∧ ∀ z k, 1 ≤ k → ∀ a, (item z k a).read.Within (u z)

attribute [instance] Source.finite Source.live

variable (D : Source m q) (d : Target.Selectors m q) (R : Nat)

def hits (z k : Nat) (t : Transcript (User (m z))) : Finset (D.samples z k) :=
  Finset.univ.filter fun a ↦ expense (D.item z k a).policy
    (Varying.positive q z) k (d z).2.2.1 t ≤ R

theorem hits_iff {z k : Nat} {t : Transcript (User (m z))} {a : D.samples z k} :
    a ∈ hits D d R z k t ↔
      expense (D.item z k a).policy (Varying.positive q z) k (d z).2.2.1 t ≤ R := by
  simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and]

def rich (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Reach.event d z k t ∧ Fintype.card (D.samples z k) ≤ (L z+1) * (hits D d R z k t).card

def rare (L : Nat → Nat) : PublicEvent m := fun z k t ↦
  Reach.event d z k t ∧ (L z+1) * (hits D d R z k t).card < Fintype.card (D.samples z k)

def width (L : Nat → Nat) (z : Nat) := (L z+1)*(z+2)

theorem width_poly (pl : PolyBound L) : PolyBound (width L) :=
  (pl.add (PolyBound.const 1)).mul
    ((show PolyBound (fun z ↦ z) from ⟨1,0,fun _ _ ↦ by simp⟩).add (PolyBound.const 2))

def trial (W : Law m) (L : Nat → Nat) (z k : Nat)
    (v : Fin (width L z) → D.samples z k) :=
  (W z k).value (fun t ↦ rich D d R L z k t ∧ ∀ j, v j ∉ hits D d R z k t) ≤
    ENNReal.ofReal (1 / (2:ℝ)^(z+1))

theorem choose_trial (W : Law m) (L : Nat → Nat) (z k : Nat) :
    ∃ v, trial D d R W L z k v :=
  (W z k).extract_small (rich D d R L z k) (hits D d R z k)
    (fun _ yes ↦ yes.2) (Nat.succ_pos _) z

noncomputable def draw (W : Law m) (L : Nat → Nat) (z k : Nat) :=
  (choose_trial D d R W L z k).choose

end Sampling

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
