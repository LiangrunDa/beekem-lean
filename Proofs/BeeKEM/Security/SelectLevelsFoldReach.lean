module

public import Proofs.BeeKEM.Security.SelectLevelsFoldExhaust
public import Proofs.BeeKEM.Security.SelectLevelsFoldSamplePrecision
public import Proofs.BeeKEM.Security.SelectLevelsConcentrationGame
public import Proofs.BeeKEM.Security.SelectLevelsSweepResidue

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

open Levels.Online.Adaptive (Policy Encoder Reader)

variable {N : Nat → Nat}

namespace Reach

open Registration Concentration
open Attention (Law mass mass_mono Compares)

structure Entry (n u : Nat) where
  policy : Policy n u
  read : Reader policy

def blank (n u : Nat) : Entry n u where
  policy := ⟨fun _ ↦ false,fun _ _ ↦ false,fun _ _ _ _ ↦ rfl⟩
  read := ⟨fun _ ↦ ⟨fun _ ↦ false,u+1⟩,fun _ ↦ rfl⟩

def budget (q : Nat → Nat) (b z : Nat) := q z+1+z^b

theorem budget_poly (pq : PolyBound q) (b : Nat) : PolyBound (budget q b) :=
  (pq.add (PolyBound.const 1)).add ⟨b,0,fun _ _ ↦ le_rfl⟩

def Pool (m q : Nat → Nat) (b z : Nat) :=
  {c : Entry (m z) (q z) // c.read.Within (budget q b z)}

def empty (m q : Nat → Nat) (b z : Nat) : Pool m q b z :=
  ⟨blank _ _,fun _ _ _ ↦ Nat.le_add_right _ _⟩

instance (m q : Nat → Nat) (b z : Nat) : Nonempty (Pool m q b z) := ⟨empty m q b z⟩

structure Solo (m q : Nat → Nat) where
  atWindow : ∀ z, Nat → Entry (m z) (q z)
  fee : ∃ u, PolyBound u ∧ ∀ z k, 1 ≤ k → (atWindow z k).read.Within (u z)

def serves (d : Target.Selectors m q) (z k : Nat) (c : Entry (m z) (q z))
    (t : Transcript (User (m z))) :=
  Covers (c.policy.atLog t) (Varying.positive q z) k (d z).2.2.1 t

def accepts (d : Target.Selectors m q) (p : PublicEvent m) (c : Solo m q) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ serves d z k (c.atWindow z k) t

def event (d : Target.Selectors m q) := relevant d (Slice.clear d)

def Local (W : Law m) (d : Target.Selectors m q) :=
  ∀ a : Nat, ∃ b l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    Frequent (W z k) (event d z k) (fun c : Pool m q b z ↦ serves d z k c.val)
      (z^a) (z^b)

def Detectable (W : Law m) (d : Target.Selectors m q) :=
  ∀ p : PublicEvent m, (∀ z k t, p z k t → event d z k t) →
    (∀ c : Solo m q, UniformSmall (mass q W (accepts d p c))) →
      UniformSmall (mass q W p)

def Directories (W : Law m) (d : Target.Selectors m q) :=
  ∀ a, ∃ B : Rules m q, Accuracy a (mass q W (B.gap d (Slice.clear d)))

def Diffuse (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) :=
  (∀ z k t, p z k t → event d z k t) ∧
    ∀ c : Solo m q, UniformSmall (mass q W (accepts d p c))

end Reach

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Policies
