module

public import Proofs.BeeKEM.Security.SelectLevelsFoldScreenAll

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

namespace Cutoff

open Attention (Law)
open Limit (Near Thin)
open Pinned (Precise selectFlex selectRaw)

variable {W : Law m} {d : Target.Selectors m q} {e : PublicEvent m}
    {u : Spot.Test m q} {s : Schedule q} {a b z k : Nat}

theorem plus {x y : ℝ} {c : ℝ≥0∞} (hb : ENNReal.ofReal |x - y| ≤ c) :
    ENNReal.ofReal |x| ≤ c + ENNReal.ofReal |y| := by
  refine le_trans ?_ (add_le_add_left hb _)
  rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using abs_add_le (x - y) y

def charge (D : Library m q) (z : Nat) := (D.size z+1) * loss m (expanded m q) z

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq in
theorem charge_poly (D : Library m q) : PolyBound (charge D) :=
  (D.poly.add (PolyBound.const 1)).mul (loss_poly pm (Forecast.poly pm pq))

variable (s : Schedule q)
include pm pq room ok

theorem flex_cost (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (T : FlexCase P bits m q) (b : Nat) :
    ∃ (X : FlexCase P bits m q) (D : Library m q) (j : Tokens m (expanded m q))
      (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      X.d = T.d ∧ FlexHard hh S s b X ∧
      FlexMarked (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z, flexKI S hh T.player z (s.win z) ≤
        ε z + (charge D z : ℝ≥0∞) * flexKI S (Varying.positive (expanded m q)) c.C.player z 1 +
        magnitude (flexEvent hh S X (vote m)) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨X,eq,hard,rate⟩ := flex_cut (hh := hh) (S := S) pm pq s T b
  obtain ⟨D,same⟩ := Limit.implement (flexLaw hh S T) T.d pm pq b
  obtain ⟨_,j,c,ε,_,mark,small,low⟩ := D.flex_loss (hh := hh) pm pq room ok T sec
  refine ⟨X,D,j,c,ε,eq,hard,mark,small,fun z ↦ ?_⟩
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  specialize low z _ (s.pos z)
  rw [same.flex T,cap] at low
  rw [← hard.vote_eq,rate,Phase.Private.flex_eq]
  exact plus low

theorem raw_cost (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (A : RawCase P bits m q) (b : Nat) :
    ∃ (X : RawCase P bits m q) (D : Library m q) (j : Tokens m (expanded m q))
      (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      X.d = A.d ∧ RawHard hh S s b X ∧
      RawMarked (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z, rawKI S hh A.player q z (s.win z) ≤
        ε z + (charge D z : ℝ≥0∞) * rawKI S (Varying.positive (expanded m q)) c.C.player (expanded m q) z 1 +
        magnitude (rawEvent hh S X (vote m)) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨X,eq,hard,rate⟩ := raw_cut (hh := hh) (S := S) pm pq s A b
  obtain ⟨D,same⟩ := Limit.implement (rawLaw hh S A) A.d pm pq b
  obtain ⟨_,j,c,ε,_,mark,small,low⟩ := D.raw_loss (hh := hh) pm pq room ok A sec out
  refine ⟨X,D,j,c,ε,eq,hard,mark,small,fun z ↦ ?_⟩
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  specialize low z _ (s.pos z)
  rw [same.raw A,cap] at low
  rw [← hard.vote_eq,rate,Phase.Private.raw_eq]
  exact plus low

end Cutoff

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
