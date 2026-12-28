module

public import Proofs.BeeKEM.Security.SelectLevelsFoldDelayFixedBudget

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

namespace Padded

open Instant
open Primary (Addresses)
open Cutoff (vote)
variable {d : Target.Selectors m q} {p : Flags m} {s : Schedule q} {z k : Nat}
    {T : Tagged P bits m q σ (fun _ ↦ 0)}
    {A : Phase.Private.Original P bits m σ (fun _ ↦ 0)}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open Many Many.Trees.Signed.Leaf.Pack Many.Trees.Signed.Leaf.Pack.Column
open Many.Trees.Signed.Leaf.Pack.Column.Shared (sign label Gates flex_family raw_family
  FlexValid RawValid flex_outputs raw_outputs one_side finish leaves_poly)
open Storage.Branch.Cells.Local (leaves)

variable {D : Library m q} {u : Many.Test m q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}

include pm pq room ok

theorem flex_cost (C : FlexCase P bits m q) (s : Schedule q) (cover : Covers D u)
    (b R d : Nat) (H : Exempt m) (size : ∀ z, (H z).card ≤ R) (pl : PolyBound L)
    (sec : WithRegistration S (expanded m q) reveal (flex_menu pm pq S)) :
    ∃ (E : Library m q) (gates : Gates m q d)
      (w : Schedule q) (b₀ : Pinned.Choice (E.groups pm pq)) (j : Cells C.d) (ε : Nat → ℝ≥0∞),
      E.size = Shared.budget D L b R d ∧ FlexValid hh S H u b L s C.d (flex_family C s gates) ∧
      Negligible ε ∧
      ∀ z, flexKI S hh C.player z (s.win z) ≤
        ε z + (charge E C.d z : ℝ≥0∞) *
          magnitude (flexEvent (Varying.positive (expanded m q)) S
            (flex_run pm pq S C E w b₀ j).C (vote m)) z 1 +
        leaves (m z) (q z) d * gain s (fun z ↦ sign (totalFlex hh S C.player z (s.win z)))
          (fun l ↦ flexEvent hh S C (Shared.label gates l)) z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨E,gates,sz,valid,low⟩ := flex_outputs (hh := hh) (S := S) pm pq C cover b R d H size pl
    s (fun z ↦ sign (totalFlex hh S C.player z (s.win z)))
  obtain ⟨w,b₀,j,ε,small,err⟩ := flex_loss (hh := hh) pm pq room ok sec C E
  refine ⟨E,gates,w,b₀,j,ε,sz,valid,small,fun z ↦ ?_⟩
  specialize err z _ (s.pos z)
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  rw [cap] at err
  rw [Phase.Private.flex_eq]
  exact (one_side err).trans (add_le_add le_rfl (low z).2)

theorem raw_cost (C : RawCase P bits m q) (s : Schedule q) (cover : Covers D u)
    (b R d : Nat) (H : Exempt m) (size : ∀ z, (H z).card ≤ R) (pl : PolyBound L)
    (sec : WithRegistration S (expanded m q) reveal (raw_menu pm pq S))
    (out : ∀ J : RawPlan P bits m q, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (raw_root pm pq S J)) :
    ∃ (E : Library m q) (gates : Gates m q d)
      (w : Schedule q) (b₀ : Pinned.Choice (E.groups pm pq)) (j : Cells C.d) (ε : Nat → ℝ≥0∞),
      E.size = Shared.budget D L b R d ∧ RawValid hh S H u b L s C.d (raw_family C s gates) ∧
      Negligible ε ∧
      ∀ z, rawKI S hh C.player q z (s.win z) ≤
        ε z + (charge E C.d z : ℝ≥0∞) *
          magnitude (rawEvent (Varying.positive (expanded m q)) S
            (raw_run pm pq S C E w b₀ j).C (vote m)) z 1 +
        leaves (m z) (q z) d * gain s (fun z ↦ sign (totalRaw m q h hh S C.player z (s.win z)))
          (fun l ↦ rawEvent hh S C (Shared.label gates l)) z := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨E,gates,sz,valid,low⟩ := raw_outputs (hh := hh) (S := S) pm pq C cover b R d H size pl
    s (fun z ↦ sign (totalRaw m q h hh S C.player z (s.win z)))
  obtain ⟨w,b₀,j,ε,small,err⟩ := raw_loss (hh := hh) pm pq room ok sec out C E
  refine ⟨E,gates,w,b₀,j,ε,sz,valid,small,fun z ↦ ?_⟩
  specialize err z _ (s.pos z)
  have cap : clipped q z (s.win z) = s.win z := min_eq_left (s.cap z)
  rw [cap] at err
  rw [Phase.Private.raw_eq]
  exact (one_side err).trans (add_le_add le_rfl (low z).2)

end Padded

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
