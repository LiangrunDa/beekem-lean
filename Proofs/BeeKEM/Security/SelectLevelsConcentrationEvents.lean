module

public import Proofs.BeeKEM.Security.SelectLevelsConcentrationTable

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Attention

open Concentration
open Replay.Mixed (Seed encode)

abbrev Law (m : Nat → Nat) := ∀ z, Nat → Weights (Transcript (User (m z)))
abbrev Single (m q : Nat → Nat) := ∀ z, Nat → Seed (m z) (q z) (height q z)

def eligible (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Density.Needed (Varying.positive q z) k (d z).2.2.1 (fun _ ↦ True)

def serves (d : Target.Selectors m q) (z k : Nat) (c : Seed (m z) (q z) (height q z))
    (t : Transcript (User (m z))) :=
  (Evidence.byLog (q z) (height q z) k t).Valid (encode (d z).2.2.1 c)

noncomputable def mass (q : Nat → Nat) (W : Law m) (p : PublicEvent m) (z k : Nat) :=
  (W z (clipped q z k)).value (p z (clipped q z k))

def captured (d : Target.Selectors m q) (p : PublicEvent m) (c : Single m q) : PublicEvent m :=
  fun z k t ↦ p z k t ∧ serves d z k (c z k) t

def missed (d : Target.Selectors m q) (C : References m q) : PublicEvent m :=
  fun z k ↦ miss (eligible d z k) (serves d z k) (C.table z k)

def Detectable (W : Law m) (d : Target.Selectors m q) :=
  ∀ p : PublicEvent m, (∀ z k t, p z k t → eligible d z k t) →
    (∀ c : Single m q, UniformSmall (mass q W (captured d p c))) →
      UniformSmall (mass q W p)

def Local (W : Law m) (d : Target.Selectors m q) :=
  ∀ a : Nat, ∃ b l : Nat, ∀ z ≥ l, ∀ k, 1 ≤ k → k ≤ q z+2 →
    Frequent (W z k) (eligible d z k) (serves d z k) (z^a) (z^b)

def Directories (W : Law m) (d : Target.Selectors m q) :=
  ∀ a, ∃ C : References m q, Accuracy a (mass q W (missed d C))

def Precise (W : Law m) (d : Target.Selectors m q) :=
  ∀ a, Admission.Compact d fun e ↦ Accuracy a (mass q W e)

variable {d : Target.Selectors m q} {W : Law m} {C : References m q} {p r : PublicEvent m}

theorem mass_mono (sub : ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ t, p z k t → r z k t)
    (z k : Nat) (pos : 1 ≤ k) : mass q W p z k ≤ mass q W r z k :=
  (W z _).mono (sub z _ (clipped_pos q z pos) (clipped_le q z k))

end Attention

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
