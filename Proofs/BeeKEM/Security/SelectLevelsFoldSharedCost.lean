module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedOutputs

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

namespace Shared

open Storage.Branch.Cells (initial)
open Pinned (Schedule)
variable {H : Exempt m} {X : Trial m q N d} {E : Library m q} {v : Test m q}

variable {I : Location q} {J : Regions m d} {V : Label d → Law m}

variable {c : Target.Selectors m q}

open Storage.Branch.Cells.Local (nodes leaves)
variable {w : Nat → Bool}

open Cutoff (FlexSays RawSays)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq room ok

theorem flex_cost (C : FlexCase P bits m q) (s : Schedule q) (cover : Covers D u)
    (b R d : Nat) (H : Exempt m) (size : ∀ z, (H z).card ≤ R) (pl : PolyBound L)
    (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S)) :
    ∃ (E : Library m q) (gates : Gates m q d)
      (j : Tokens m (expanded m q)) (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      E.size = budget D L b R d ∧ FlexValid hh S H u b L s C.d (flex_family C s gates) ∧
      FlexSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z, flexKI S hh C.player z (s.win z) ≤
        ε z + (Cutoff.charge E z : ℝ≥0∞) *
          magnitude (flexEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        leaves (m z) (q z) d * gain s (fun z ↦ sign (totalFlex hh S C.player z (s.win z)))
          (fun l ↦ flexEvent hh S C (label gates l)) z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨E,gates,sz,valid,low⟩ := flex_outputs (hh := hh) (S := S) pm pq C cover b R d H size pl
    s (fun z ↦ sign (totalFlex hh S C.player z (s.win z)))
  obtain ⟨_,j,Y,ε,_,mark,small,err⟩ := E.flex_loss (hh := hh) pm pq room ok C sec
  obtain ⟨c,_,_,said,eq⟩ := Cutoff.flex_report pm (Forecast.poly pm pq) mark
  refine ⟨E,gates,j,c,ε,sz,valid,said,small,fun z ↦ ?_⟩
  specialize err z _ (s.pos z)
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  rw [cap,eq] at err
  rw [Phase.Private.flex_eq]
  exact (one_side err).trans (add_le_add le_rfl (low z).2)

theorem raw_cost (C : RawCase P bits m q) (s : Schedule q) (cover : Covers D u)
    (b R d : Nat) (H : Exempt m) (size : ∀ z, (H z).card ≤ R) (pl : PolyBound L)
    (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c)) :
    ∃ (E : Library m q) (gates : Gates m q d)
      (j : Tokens m (expanded m q)) (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      E.size = budget D L b R d ∧ RawValid hh S H u b L s C.d (raw_family C s gates) ∧
      RawSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z, rawKI S hh C.player q z (s.win z) ≤
        ε z + (Cutoff.charge E z : ℝ≥0∞) *
          magnitude (rawEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        leaves (m z) (q z) d * gain s (fun z ↦ sign (totalRaw m q h hh S C.player z (s.win z)))
          (fun l ↦ rawEvent hh S C (label gates l)) z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨E,gates,sz,valid,low⟩ := raw_outputs (hh := hh) (S := S) pm pq C cover b R d H size pl
    s (fun z ↦ sign (totalRaw m q h hh S C.player z (s.win z)))
  obtain ⟨_,j,Y,ε,_,mark,small,err⟩ := E.raw_loss (hh := hh) pm pq room ok C sec out
  obtain ⟨c,_,_,said,eq⟩ := Cutoff.raw_report pm (Forecast.poly pm pq) mark
  refine ⟨E,gates,j,c,ε,sz,valid,said,small,fun z ↦ ?_⟩
  specialize err z _ (s.pos z)
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  rw [cap,eq] at err
  rw [Phase.Private.raw_eq]
  exact (one_side err).trans (add_le_add le_rfl (low z).2)

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
