module

public import Proofs.BeeKEM.Security.SelectLevelsFoldMatchReduce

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

namespace Restricted

open Pinned.Ancestry (groups audit)

variable {G : Flags m → Prop}

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

include pm pq room ok

theorem flex_split (sec : WithRegistration S (expanded m q) reveal (tagged pm (Forecast.poly pm pq) S G))
    (T : FlexCase P bits m q) (B : Split T.d)
    (legal : ∀ r : Pinned.Choice B.G, G (fun z ↦ B.table z (r z))) :
    ∃ (r : Pinned.Choice B.G) (j : Tokens m (expanded m q))
      (c : TaggedSet P bits m (expanded m q) G) (ε : Nat → ℝ≥0∞),
      c.val.flags = (fun z ↦ B.table z (r z)) ∧
      FlexMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → magnitude (flexEvent hh S T (event B.accept)) z (clipped q z k) ≤
        ε z + (B.factor z : ℝ≥0∞) * flexKI S (Varying.positive (expanded m q)) c.val.C.player z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,r,high⟩ := B.peak_cell (flexScore hh S T) (flex_additive hh S T)
  let p : Flags m := fun z ↦ B.table z (r z)
  let u := Pinned.cell T.d B.G B.accept r
  let X := Immediate.tagged S.fill w p (tests w u) T.player
  have fast : FlexFast X :=
    Immediate.flex_fast _ _ _ _ pm pq (paid w u) T.fast
  have ord : Flex p X := by
    intro z l ids
    unfold X
    rw [Immediate.flex_player]
    have rule := Instant.fixed (S.fill z) (p z) (w.win z) (tests w u z)
      (flexPlayer T.player l z (ids ∘ Collect.slot (longer m q z)))
    rw [flags_rule] at rule
    exact rule.ordered
  obtain ⟨j,c,ε,flags,mark,small,low⟩ :=
    flex_reduce (hh := Varying.positive (expanded m q)) pm (Forecast.poly pm pq) (Family.enough _)
      ok sec (PolyBound.const 0) (legal r) ord fast
  refine ⟨r,j,c,_,flags,mark,small.mul_poly B.G.poly,fun z k hk ↦ ?_⟩
  have eq : flexKI S (Varying.positive (expanded m q)) X z 1 =
      magnitude (flexEvent hh S T (event u)) z (w.win z) := by
    rw [Phase.Private.flex_eq,magnitude,magnitude,flex_selected (hh := hh) room w T (B.guarded r) z]
  have le := low z
  rw [eq] at le
  apply (high z k hk).trans
  rw [Split.factor,Nat.cast_mul,mul_assoc,← mul_add]
  exact mul_le_mul_right le _

theorem raw_split (sec : WithRegistration S (expanded m q) reveal (plain pm (Forecast.poly pm pq) S G))
    (out : ∀ a : PlainSet P bits m (expanded m q) G, RandomBits.Unary.Root S.S S.T (expanded m q) S.e
      (root pm (Forecast.poly pm pq) S G a))
    (A : RawCase P bits m q) (B : Split A.d)
    (legal : ∀ r : Pinned.Choice B.G, G (fun z ↦ B.table z (r z))) :
    ∃ (r : Pinned.Choice B.G) (j : Tokens m (expanded m q))
      (c : PlainSet P bits m (expanded m q) G) (ε : Nat → ℝ≥0∞),
      c.val.flags = (fun z ↦ B.table z (r z)) ∧
      RawMarked (Varying.positive (expanded m q)) S c.val j ∧ Negligible ε ∧
      ∀ z k, 1 ≤ k → magnitude (rawEvent hh S A (event B.accept)) z (clipped q z k) ≤
        ε z + (B.factor z : ℝ≥0∞) * rawKI S (Varying.positive (expanded m q)) c.val.C.player (expanded m q) z 1 := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  obtain ⟨w,r,high⟩ := B.peak_cell (rawScore hh S A) (raw_additive hh S A)
  let p : Flags m := fun z ↦ B.table z (r z)
  let u := Pinned.cell A.d B.G B.accept r
  let X := Immediate.original S.fill w p (tests w u) A.player
  have fast : RawFast (expanded m q) X :=
    Immediate.raw_fast _ _ _ _ pm pq (paid w u) A.fast
  have ord : Raw p (expanded m q) X := by
    intro z l
    unfold X
    rw [Immediate.raw_player]
    have rule := Instant.fixed (S.fill z) (p z) (w.win z) (tests w u z)
      (rawPlayer q A.player l z)
    rw [flags_rule] at rule
    exact rule.ordered
  obtain ⟨j,c,ε,flags,mark,small,low⟩ :=
    raw_reduce (hh := Varying.positive (expanded m q)) pm (Forecast.poly pm pq) (Family.enough _)
      ok sec out (PolyBound.const 0) (legal r) ord fast
  refine ⟨r,j,c,_,flags,mark,small.mul_poly B.G.poly,fun z k hk ↦ ?_⟩
  have eq : rawKI S (Varying.positive (expanded m q)) X (expanded m q) z 1 =
      magnitude (rawEvent hh S A (event u)) z (w.win z) := by
    rw [Phase.Private.raw_eq,magnitude,magnitude,raw_selected (hh := hh) room w A (B.guarded r) z]
  have le := low z
  rw [eq] at le
  apply (high z k hk).trans
  rw [Split.factor,Nat.cast_mul,mul_assoc,← mul_add]
  exact mul_le_mul_right le _

end Restricted

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
