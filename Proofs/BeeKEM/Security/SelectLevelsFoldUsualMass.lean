module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFundsResult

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

def notAt (u : Many.Test m q) : Many.Test m q := fun z k i t ↦ ¬ u z k i t

noncomputable def weight (W : Law m) (u : Many.Test m q) :=
  mass q W (Many.someSlot u)

noncomputable def error (W : Law m) (u : Many.Test m q) :=
  weight W (notAt u)

def Actual (W : Law m) (q : Nat → Nat) :=
  ∀ ⦃p e : PublicEvent m⦄, RealSub q p e → ∀ ⦃z k⦄, 1 ≤ k → k ≤ q z+2 →
    (W z k).value (p z k) ≤ (W z k).value (e z k)

theorem Actual.eventual (real : Actual W q) (sub : Sub u v) :
    ∃ N, ∀ z ≥ N, ∀ k, 1 ≤ k → weight W u z k ≤ weight W v z k := by
  obtain ⟨N,more⟩ := sub
  let e : PublicEvent m := fun z k t ↦ N ≤ z → Many.someSlot v z k t
  have imp : RealSub q (Many.someSlot u) e := by
    rintro z k pos cap t run ⟨i,hit,has⟩ late
    exact ⟨i,hit,more late pos cap run hit has⟩
  refine ⟨N,fun z late k pos ↦ ?_⟩
  have le := real imp (clipped_pos q z pos) (clipped_le q z k)
  exact le.trans ((W z _).mono fun _ yes ↦ yes late)

theorem Actual.less (real : Actual W q) (sub : Sub u v) (few : Accuracy a (weight W v)) :
    Accuracy a (weight W u) := by
  obtain ⟨N,le⟩ := real.eventual sub
  obtain ⟨M,small⟩ := few
  refine ⟨max N M,fun z hz k hk ↦ ?_⟩
  obtain ⟨n,m⟩ := max_le_iff.mp hz
  exact (mul_le_mul_right (le z n k hk) _).trans (small z m k hk)

theorem Actual.weaken (real : Actual W q) (sub : Sub u v) (few : Accuracy a (error W u)) :
    Accuracy a (error W v) := by
  obtain ⟨N,le⟩ := sub
  refine real.less (u := notAt v) (v := notAt u) ⟨N,?_⟩ few
  exact fun _ _ hz pos cap _ _ run hit no yes ↦ no (le hz pos cap run hit yes)

def Approx (W : Law m) (q : Nat → Nat) :=
  ∀ a : Nat, ∃ u : Many.Test m q, Past.clear u ∧ Past.affordable u ∧ Accuracy a (error W u)

theorem enough (free : Past.clear u) (low : Past.affordable u)
    (few : UniformSmall (error W u)) : Approx W q :=
  fun a ↦ ⟨u,free,low,few.accuracy a⟩

theorem by_price (real : Actual W q) :
    Approx W q ↔ ∀ a : Nat, ∃ L, PolyBound L ∧ Accuracy a (error W (paid m q L)) := by
  constructor
  · intro ok a
    obtain ⟨u,free,low,few⟩ := ok a
    obtain ⟨L,pL,more⟩ := paid_sub free low
    exact ⟨L,pL,real.weaken more few⟩
  intro ok a
  obtain ⟨L,pL,few⟩ := ok a
  exact ⟨_,paid_clear m q L,paid_fee m q pL,few⟩

end Typical

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
