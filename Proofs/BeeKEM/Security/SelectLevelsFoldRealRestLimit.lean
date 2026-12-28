module

public import Proofs.BeeKEM.Security.SelectLevelsFoldRealRestPrice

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

namespace CountTests

open Phase.Private.Window
open Folded
open OperationTrace (middle)
open Native
open Cuts (Full price)
open Padded.Direct.Multiple (FlexTest RawTest)

variable {u : Many.Test m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

def table (m q L : Nat → Nat) : Boards m q := fun z _ _ a b c d ↦
  decide (q z-1 < a.val + b.val + (c.val+d.val) ∨
    (a.val+b.val).choose a.val * (c.val+d.val).choose c.val ≤ L z)

variable {i : Slot (q z)} {t : Transcript (User (m z))}

theorem passing :
    Pricing.Pass (table m q L z k i) (Varying.positive q z) k i t ↔
    Full (Varying.positive q z) k i t ∧ (q z-1 < Cuts.total (Varying.positive q z) k i t ∨
      price (Varying.positive q z) k i t ≤ L z) :=
  and_congr_right fun _ ↦ decide_eq_true_iff

theorem bounded (m q L : Nat → Nat) : Bounded (table m q L) L := by
  intro z k _ _ t run i hit yes
  obtain ⟨full,high|low⟩ := passing.mp yes
  · exact (high.not_ge ((Cuts.total_le run hit full).trans (Density.touched_bound run hit))).elim
  exact low

def denied (m q : Nat → Nat) : Many.Test m q := fun z k i t ↦
  Native.present (height q z) i t ∧ ¬ Full (Varying.positive q z) k i t

def expensive (m q L : Nat → Nat) : Many.Test m q := fun z k i t ↦
  let p := Varying.positive q z
  Native.present (height q z) i t ∧ Full p k i t ∧
    Cuts.total p k i t ≤ q z-1 ∧ L z < price p k i t

def residual (m q L : Nat → Nat) : Many.Test m q := fun z k i t ↦
  denied m q z k i t ∨ expensive m q L z k i t

theorem failure_eq (m q L : Nat → Nat) : failure (table m q L) = residual m q L := by
  funext z k i t
  apply propext
  simp only [failure,passing,residual,denied,expensive]
  by_cases full : Full (Varying.positive q z) k i t <;> simp [full]

theorem expensive.price_bounds (yes : expensive m q L z k i t) :
    L z < middle (q z-1) ∧ L z < middle (m z+1+i.val) :=
  ⟨yes.2.2.2.trans_le (Pricing.price_le yes.2.2.1),
    yes.2.2.2.trans_le (Pricing.early _ yes.2.1)⟩

def limit (q : Nat → Nat) := fun z ↦ middle (q z-1)

theorem short_eq (m q : Nat → Nat) : residual m q (limit q) = denied m q := by
  funext z k i t
  apply propext
  exact or_iff_left (fun high ↦ (lt_irrefl _ high.price_bounds.1))

end CountTests

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
