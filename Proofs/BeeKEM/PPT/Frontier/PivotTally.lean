module

public import Proofs.BeeKEM.PPT.Frontier.PivotStep
public import Proofs.BeeKEM.PPT.Frontier.PivotPairBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open Levels Phase.Private Phase.Private.Window
open Residual (magnitude)

variable {p : Inputs S W m q r} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {D : Phase.Private.Original P bits m σ r}
    {L w h : Nat → Nat} {H : Book m q L w} {hh : ∀ z, 0 < h z}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable (b : Boxes p) (hk : HKR S W) (se : SingleCPA S W) (out : Root S W)
    (ph : PolyBound h) (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z)
    (small : Negligible S.honestError)

open Levels.Family
open Select.Meter (Actor)
open scoped ENNReal
open Oracle.RandomBits (clipped)
open Phase.Private.Window.Sampler.Bucket (half half_poly)

open FairRows
open Phase.Learning.BatchFit.Prune.Filtered.VCD.Input

open Pieces
open Inspect (skipMirror skipMirror_fast)

variable {d : Nat → Nat} {e : Nat} (pos : ∀ z, 0 < d z)
    (time : ComputableInPolyTime d encUnary encUnary)
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Tagged P bits m q σ r}

open Levels.Family.Disclosure
open Oracle.RandomBits (clipped_le clipped_pos)

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Lottery.Retry (mean)
open Phase.Learning Phase.Learning.BatchFit.Prune

namespace Pieces

noncomputable def tally (q : Nat → Nat) (H : Nat → Nat → Nat → Nat → ℝ) (z k : Nat) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ d ∈ Finset.range (q z+1),
    ∑ i ∈ Finset.range (clipped q z k), H z (clipped q z k) d i)

theorem tally_bound {G : Curve m} {H : Nat → Nat → Nat → Nat → ℝ}
    (le : ∀ z k d i, k ≤ q z+2 → |Disclosure.step G z k d i| ≤ H z k d i) (z k : Nat) :
    magnitude (increments q G) z k ≤ tally q H z k := by
  apply ENNReal.ofReal_le_ofReal
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d _ ↦ ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  exact le _ _ _ _ (clipped_le q z k)

variable (e j : Nat) (S : Setup P bits)

noncomputable def crossing (q : Nat → Nat) (z k : Nat)
    (f : Transform (Draw (P z) (m z) (q z) (Varying.height q z)) (bits z))
    (A : Derived.Tagged (P z) (bits z) (m z) (q z)) (d i : Nat) :=
  2 * (law (Wide.draws (S.S z) (m z) (q z) (Varying.height q z)) (uniform (bits z))).real
    (cross (q := q) e (trialsBase j) (Varying.positive q) S z k f A d i)

noncomputable def rawCross (D : Phase.Private.Original P bits m σ r) (q : Nat → Nat) :=
  tally q fun z k d i ↦ mean fun a : Fin (Phase.Private.count r z) ↦
    crossing e j S q z k Data.unchanged (fun _ ↦ rawPlayer q D a.val z) d i

noncomputable def flexCross (T : Tagged P bits m q σ r) :=
  tally q fun z k d i ↦ mean fun a : Fin (Phase.Private.count r z) ↦
    crossing e j S q z k (Derived.transform (S.enc z) (S.decode z)) (flexPlayer T a.val z) d i

end Pieces

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
