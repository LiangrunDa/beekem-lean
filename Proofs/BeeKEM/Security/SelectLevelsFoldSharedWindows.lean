module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSharedCost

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

theorem flex_windows (cover : Covers D u)
    (b R d : Nat) (H : Exempt m) (size : ∀ z, (H z).card ≤ R) (pl : PolyBound L)
    (sec : WithRegistration S (expanded m q) reveal
    (taggedMenu pm (Forecast.poly pm pq) S))
    (fast : FlexFast T) :
    ∃ (C : FlexCase P bits m q) (s : Schedule q) (E : Library m q) (gates : Gates m q d)
      (j : Tokens m (expanded m q)) (c : TaggedRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      E.size = budget D L b R d ∧ FlexValid hh S H u b L s C.d (flex_family C s gates) ∧
      FlexSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → flexKI S hh T z k ≤ (Target.factor m q z : ℝ≥0∞) *
        (ε z + (Cutoff.charge E z : ℝ≥0∞) *
          magnitude (flexEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        leaves (m z) (q z) d * gain s (fun z ↦ sign (totalFlex hh S C.player z (s.win z)))
          (fun l ↦ flexEvent hh S C (label gates l)) z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨s,top⟩ := Reads.peak q (flexKI S hh T)
  obtain ⟨y,τ,B,fee,before,le⟩ := Target.flex_reduce S hh s.win ok.bits pm pq pr fast
  let C : FlexCase P bits m q := ⟨τ,y,B,fee,before⟩
  obtain ⟨E,gates,j,c,ε,sz,good,said,small,low⟩ :=
    flex_cost (hh := hh) pm pq room ok C s cover b R d H size pl sec
  refine ⟨C,s,E,gates,j,c,ε,sz,good,said,small,fun z k hk ↦ ?_⟩
  have cap : flexKI S hh T z k = flexKI S hh T z (clipped q z k) := by
    rw [Phase.Private.flex_eq S hh T,magnitude,magnitude,Disclosure.flex_capped (q := q) hh S T z k]
  rw [cap]
  exact (top z k hk).trans ((le z).trans (mul_le_mul_right (low z) _))

theorem raw_windows (cover : Covers D u)
    (b R d : Nat) (H : Exempt m) (size : ∀ z, (H z).card ≤ R) (pl : PolyBound L)
    (sec : WithRegistration S (expanded m q) reveal
    (plainMenu pm (Forecast.poly pm pq) S))
    (out : ∀ c : PlainRun P bits m (expanded m q), RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (plainRoot pm (Forecast.poly pm pq) S c))
    (fast : RawFast q A) :
    ∃ (C : RawCase P bits m q) (s : Schedule q) (E : Library m q) (gates : Gates m q d)
      (j : Tokens m (expanded m q)) (c : PlainRun P bits m (expanded m q)) (ε : Nat → ℝ≥0∞),
      E.size = budget D L b R d ∧ RawValid hh S H u b L s C.d (raw_family C s gates) ∧
      RawSays (Varying.positive (expanded m q)) S c j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → rawKI S hh A q z k ≤ (Target.factor m q z : ℝ≥0∞) *
        (ε z + (Cutoff.charge E z : ℝ≥0∞) *
          magnitude (rawEvent (Varying.positive (expanded m q)) S c.C (vote m)) z 1 +
        leaves (m z) (q z) d * gain s (fun z ↦ sign (totalRaw m q h hh S C.player z (s.win z)))
          (fun l ↦ rawEvent hh S C (label gates l)) z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨s,top⟩ := Reads.peak q (rawKI S hh A q)
  obtain ⟨y,τ,B,fee,before,le⟩ := Target.raw_reduce S hh s.win ok.bits pm pq pr fast
  let C : RawCase P bits m q := ⟨τ,y,B,fee,before⟩
  obtain ⟨E,gates,j,c,ε,sz,good,said,small,low⟩ :=
    raw_cost (hh := hh) pm pq room ok C s cover b R d H size pl sec out
  refine ⟨C,s,E,gates,j,c,ε,sz,good,said,small,fun z k hk ↦ ?_⟩
  have cap : rawKI S hh A q z k = rawKI S hh A q z (clipped q z k) := by
    rw [Phase.Private.raw_eq S hh A,magnitude,magnitude,Disclosure.raw_capped (q := q) hh S A z k]
  rw [cap]
  exact (top z k hk).trans ((le z).trans (mul_le_mul_right (low z) _))

end Shared

end Column

end Pack

end Leaf

end Signed

end Trees

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
