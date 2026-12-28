module

public import Proofs.BeeKEM.Security.SelectLevelsFoldColumnGain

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

namespace Column

open Isolated (near far)
open Cutoff (vote)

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

theorem flex_windows (C : Covers D u) (b R d : Nat) (H : Exempt m)
    (size : ∀ z, (H z).card ≤ R) (pl : PolyBound L) (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (fast : FlexFast T) :
    ∃ (E : Library m q) (s : Schedule q) (w : Nat → Bool)
      (Y : Label d → Tagged P bits m q (FinalTests.Memory m σ) r)
      (j : Tokens m (expanded m q)) (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      FlexSet hh S H u b L s Y ∧
      FlexSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ ε z + (multiplier E z : ℝ≥0∞) *
        magnitude (flexEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        scale m q d z * gain s w (fun l ↦ flexGap hh S (Y l) (vote m)) z := by
  obtain ⟨D',v,cover,sub,thin⟩ := refine_book C pm pq (flexWeights hh S T) b (amount_poly d pl)
  obtain ⟨E,X,j,c,ε,_,good,said,small,low⟩ :=
    Pack.flex_windows (hh := hh) pm pq room ok pr cover R d H size sec fast
  let pn := width_poly D' pm pq R d
  refine ⟨E,X.s,X.sign,flex pm pq pn X T,j,c,ε,flex_set pm pq pn X good sub thin fast,
    said,small,fun z k pos ↦ ?_⟩
  rw [flex_gain pm pq pn X good]
  exact low z k pos

theorem raw_windows (C : Covers D u) (b R d : Nat) (H : Exempt m)
    (size : ∀ z, (H z).card ≤ R) (pl : PolyBound L) (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (fast : RawFast q A) :
    ∃ (E : Library m q) (s : Schedule q) (w : Nat → Bool)
      (Y : Label d → Phase.Private.Original P bits m (FinalTests.Memory m σ) r)
      (j : Tokens m (expanded m q)) (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      RawSet hh S H u b L s Y ∧
      RawSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ ε z + (multiplier E z : ℝ≥0∞) *
        magnitude (rawEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        scale m q d z * gain s w (fun l ↦ rawGap hh S (Y l) q (vote m)) z := by
  obtain ⟨D',v,cover,sub,thin⟩ := refine_book C pm pq (rawWeights hh S A q) b (amount_poly d pl)
  obtain ⟨E,X,j,c,ε,_,good,said,small,low⟩ :=
    Pack.raw_windows (hh := hh) pm pq room ok pr cover R d H size sec out fast
  let pn := width_poly D' pm pq R d
  refine ⟨E,X.s,X.sign,raw pm pq pn X A,j,c,ε,raw_set pm pq pn X good sub thin fast,
    said,small,fun z k pos ↦ ?_⟩
  rw [raw_gain pm pq pn X good]
  exact low z k pos

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
