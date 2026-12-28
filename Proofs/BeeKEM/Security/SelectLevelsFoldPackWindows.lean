module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPackSelect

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

namespace Many

open Storage.Many (Safe Fixed All)
open Phase.Private.Window
variable {D : Library m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Storage (defects)
open Limit (Near)

variable {t : Transcript (User (m z))} {i : Slot (q z)} {b : Nat}

namespace Trees

open Storage.Branch (Request Word Fork)
open Attention (Law)
variable {p : PublicEvent m} {u : Test m q} {W : Law m} {R d : Nat}

namespace Signed

open Storage.Branch.Cells (Positive oriented)
variable {F : Score m} {sgn : Bool} {τ : Nat → Nat → ℝ}

namespace Leaf

variable {N : Nat → Nat}

namespace Pack

open Storage.Branch (literal focus nonempty)
open Finset (univ mem_univ univ_nonempty)

open Cutoff (FlexSays RawSays vote)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable (pr : PolyBound r)
include pm pq room ok pr

theorem flex_windows (C : Covers D u) (R d : Nat) (H : Exempt m)
    (size : ∀ z, (H z).card ≤ R) (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (fast : FlexFast T) :
    ∃ (E : Library m q) (X : Trial m q (width D R d) d)
      (j : Tokens m (expanded m q)) (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      E.size = width D R d ∧ Fits X H u ∧
      FlexSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ ε z + (multiplier E z : ℝ≥0∞) *
        magnitude (flexEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        scale m q d z * ENNReal.ofReal (rate X (flexScore hh S T) z) := by
  obtain ⟨X,good,stop⟩ := select (flexScore hh S T) (flex_add hh S T) D u R d H size
  obtain ⟨E,sz,bound⟩ := Signed.flex_bound (hh := hh) (S := S) pm pq T C R d
    (fun z _ ↦ rate X (flexScore hh S T) z) (fun _ _ ↦ nn)
  obtain ⟨j,c,ε,said,small,low⟩ := Many.flex_loss (hh := hh) pm pq room ok pr E sec fast
  refine ⟨E,X,j,c,ε,sz,good,said,small,fun z k pos ↦ (low z k pos).trans ?_⟩
  exact add_le_add le_rfl (bound _ _ (clipped_le q z k)
    (stop _ _ (clipped_pos q z pos) (clipped_le q z k)))

theorem raw_windows (C : Covers D u) (R d : Nat) (H : Exempt m)
    (size : ∀ z, (H z).card ≤ R) (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (fast : RawFast q A) :
    ∃ (E : Library m q) (X : Trial m q (width D R d) d)
      (j : Tokens m (expanded m q)) (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      E.size = width D R d ∧ Fits X H u ∧
      RawSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ ε z + (multiplier E z : ℝ≥0∞) *
        magnitude (rawEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        scale m q d z * ENNReal.ofReal (rate X (rawScore hh S A q) z) := by
  obtain ⟨X,good,stop⟩ := select (rawScore hh S A q) (raw_add hh S A q) D u R d H size
  obtain ⟨E,sz,bound⟩ := Signed.raw_bound (hh := hh) (S := S) pm pq A C R d
    (fun z _ ↦ rate X (rawScore hh S A q) z) (fun _ _ ↦ nn)
  obtain ⟨j,c,ε,said,small,low⟩ := Many.raw_loss (hh := hh) pm pq room ok pr E sec out fast
  refine ⟨E,X,j,c,ε,sz,good,said,small,fun z k pos ↦ (low z k pos).trans ?_⟩
  exact add_le_add le_rfl (bound _ _ (clipped_le q z k)
    (stop _ _ (clipped_pos q z pos) (clipped_le q z k)))

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
