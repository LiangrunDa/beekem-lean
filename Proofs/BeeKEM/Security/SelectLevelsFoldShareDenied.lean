module

public import Proofs.BeeKEM.Security.SelectLevelsFoldShareOnly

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

theorem denied_iff (p : Slot (q z)) (i : Slot (q z)) (t : Transcript (User (m z))) :
    CountTests.denied m q z k i t ↔ CountTests.denied m q z k i (record p.val t) := by
  have sim := Survives.Position.follows p.val t
  have same : OperationTrace.Same t (record p.val t) := ⟨rfl,Phase.events sim.edits⟩
  simp only [CountTests.denied,Native.present,same.least (Varying.positive q z),
    Native.Pricing.full (Varying.positive q z) sim]

theorem includes (pm : PolyBound m) (pq : PolyBound q) :
    Transfer.Includes (condition pm pq) (CountTests.denied m q) := by
  intro z k _ _ t _ no
  rw [excluded] at no
  obtain ⟨p,hit,i,ask,bad⟩ := no
  exact ⟨i,⟨hit,(Survives.Position.follows p.val t).asked _ ask⟩,(denied_iff p i t).mpr bad⟩

theorem close_iff {x y : Amount} (low : UniformSmall (magnitude y)) :
    UniformSmall (magnitude x) ↔ Residual.Close x y := by
  refine ⟨fun small ↦ ?_,fun close ↦ close.transfer low⟩
  refine (small.add low).mono fun z k _ ↦ ?_
  simp only [magnitude,← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (abs_sub _ _)

end Wallet

end Share

end ByRequest

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
