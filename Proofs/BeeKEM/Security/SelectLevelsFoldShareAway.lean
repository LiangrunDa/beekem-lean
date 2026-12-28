module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareConflict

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

open Folded
open Cuts (Full)
open CountTests (denied)

namespace Wallet

variable {W : Law m} {u : Event m q}

def away (W : Law m) (q : Nat → Nat) : Law m := fun z k ↦ {
  value := fun p ↦ (W z k).value fun t ↦ p t ∧ ¬ conflict m q z k t
  empty := by simp [(W z k).empty]
  bound := fun _ ↦ (W z k).bound _
  mono := fun e ↦ (W z k).mono fun _ x ↦ ⟨e _ x.1,x.2⟩
  split := by
    intro p r
    rw [(W z k).split (fun t ↦ p t ∧ ¬ conflict m q z k t) r]
    congr 1 <;> apply congrArg (W z k).value <;> funext t <;> apply propext <;> tauto }

theorem mass_away (W : Law m) (u : Event m q) :
    mass q (away W q) (anyAt u) = mass q W (anyAt (clear u)) := by
  funext z k
  unfold mass away
  apply congrArg (W _ _).value
  funext t
  exact propext exists_and_right.symm

theorem below (W : Law m) (u : Event m q) (z k : Nat) :
    mass q (away W q) (anyAt u) z k ≤ mass q W (anyAt u) z k :=
  (W z _).mono fun _ h ↦ h.1

theorem diffuse_away (pq : PolyBound q) (thin : Diffuse W u) : Diffuse (away W q) u := by
  refine (diffuse_iff pq).mpr ⟨thin.1,fun B ↦ ?_⟩
  exact (thin.any_covered pq B).mono fun z k _ ↦ below W _ z k

theorem small_clear (pq : PolyBound q) (thin : Diffuse W u)
    (good : Directories (away W q) q) : UniformSmall (mass q W (anyAt (clear u))) := by
  rw [← mass_away]
  exact good.detectable pq u (diffuse_away pq thin)

theorem characterization (W : Law m) :
    Directories (away W q) q ↔ ∀ a, ∃ B : Policies.Rules m q,
      Accuracy a (mass q W (fun z k t ↦
        Many.someSlot (uncovered B) z k t ∧ ¬ conflict m q z k t)) := Iff.rfl

end Wallet

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
