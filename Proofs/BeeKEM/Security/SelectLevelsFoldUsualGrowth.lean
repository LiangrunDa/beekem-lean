module

public import Proofs.BeeKEM.Security.SelectLevelsFoldUsualTail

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Supported

open Storage.Many (Follows follows)

open ByRequest.Static
open Output (Sub)

namespace Typical

open Attention (Law mass)
variable {W : Law m} {a : Nat}

def Nested (B : Nat → Many.Test m q) :=
  ∀ ⦃z k d e⦄, 1 ≤ z → d ≤ e → ∀ ⦃i t⦄, B d z k i t → B e z k i t

def atLevel (B : Nat → Many.Test m q) (R : Nat → Nat) : Many.Test m q :=
  fun z k i t ↦ B (R z) z k i t

theorem thresholds (B : Nat → Many.Test m q) (nested : Nested B) (W : Law m) :
    (∀ a : Nat, ∃ d, Accuracy a (error W (B d))) ↔
      ∀ R, Growing R → UniformSmall (error W (atLevel B R)) := by
  apply tail_iff (fun d ↦ error W (B d))
  intro z k d e pos _ le
  apply (W z (clipped q z k)).mono
  rintro t ⟨i,hit,no⟩
  exact ⟨i,hit,fun has ↦ no (nested pos le has)⟩

def power (m q : Nat → Nat) (d : Nat) := paid m q (fun z ↦ z^d)

theorem powers (m q : Nat → Nat) : Nested (power m q) := by
  rintro z k d e pos le i t ⟨free,low⟩
  exact ⟨free,low.trans (Nat.pow_le_pow_right pos le)⟩

theorem by_power (real : Actual W q) :
    Approx W q ↔ ∀ a : Nat, ∃ d, Accuracy a (error W (power m q d)) := by
  rw [by_price real]
  constructor
  · intro all a
    obtain ⟨L,⟨d,N,le⟩,few⟩ := all a
    refine ⟨d,real.weaken ⟨N,?_⟩ few⟩
    exact fun z _ late _ _ _ _ _ _ has ↦ ⟨has.1,has.2.trans (le z late)⟩
  intro all a
  obtain ⟨d,few⟩ := all a
  exact ⟨_,⟨d,0,fun _ _ ↦ le_rfl⟩,few⟩

theorem by_growth (real : Actual W q) :
    Approx W q ↔ ∀ R, Growing R →
      UniformSmall (error W (paid m q (fun z ↦ z^(R z)))) :=
  (by_power real).trans (thresholds _ (powers m q) W)

theorem local_growth (pq : PolyBound q) {R : Nat → Nat} (fit : Past.fits q R)
    (few : ∀ D, Growing D → UniformSmall (error W (atLevel (options m q R) D))) :
    Approx W q := by
  have nested : Nested (options m q R) := by
    intro z k d e _ le i t has
    rcases has with yes|yes|⟨free,low⟩|yes
    · exact .inl yes
    · exact .inr (.inl yes)
    · exact .inr (.inr (.inl ⟨free,low.trans le⟩))
    exact .inr (.inr (.inr yes))
  intro a
  obtain ⟨d,small⟩ := (thresholds _ nested W).mpr few a
  exact ⟨_,options_clear m q R d,options_fee m pq fit d,small⟩

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
