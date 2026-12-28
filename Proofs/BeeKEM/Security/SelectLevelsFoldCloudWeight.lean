module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCloudVote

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

namespace Isolated

open Attention (Law)
open Finset
variable {W : Law m} {u : Test m q} {E : Library m q}

def Sparse (W : Law m) (s : Schedule q) (u : Test m q) (b : Nat) :=
  ∀ z, ∀ B : ArrayAt m q z, (z : ℝ≥0∞)^b *
    (W z (s.win z)).value (fun t ↦ t.guess = true ∧ fits u b z (s.win z) B t) ≤ 1

def Valid (W : Law m) (D : Library m q) (u : Test m q) (b : Nat) :=
  ∀ z k, k ≤ q z+2 → ∀ B : ArrayAt m q z, (z : ℝ≥0∞)^b *
    (W z k).value (fun t ↦ Timing.Actual t.dag t.log ∧ excluded D z k t ∧ fits u b z k B t) ≤ 1

open Cutoff (vote)
variable {S : Setup P bits} {hh : ∀ z, 0 < h z} (pm : PolyBound m) (pq : PolyBound q)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

theorem flex_actual (T : Tagged P bits m q σ r)
    (low : Valid (flexWeights hh S T) D u b) : rare (flexWeights hh S T) D u b := by
  intro z k _ cap B
  refine le_trans ?_ (low z k cap B)
  refine mul_le_mul_right ?_ _
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  apply blend_mono (Phase.Private.positive r z)
  intro j
  exact Replay.Script.weight (high := Varying.positive q z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (flexPlayer T j.val z) (S.S z)
    (Actor.tagged_limit (fix T j.val) z) (Family.space q z) (hh z)
    (fun t run yes ↦ ⟨run.log.toActual,yes⟩)

theorem flex_filter (T : Tagged P bits m q σ r) (s : Schedule q) (z : Nat)
    (p : Transcript (User (m z)) → Prop) (yes : ∀ t, p t → t.guess = true) :
    (flexWeights hh S (FinalTests.tagged (gate D pm pq) s.win T) z (s.win z)).value p =
      (flexWeights hh S T z (s.win z)).value (fun t ↦ p t ∧ ((gate D pm pq).run z (s.win z) t).value = true) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [flexWeights,FinalTests.flex_player,blend]
  refine congrArg (· / _) (sum_congr rfl fun j _ ↦ ?_)
  exact EndFilter.weight (q := q z) (hh z) (S.K z) (S.e z)
    (Derived.transform (S.enc z) (S.decode z)) (s.win z) (flexPlayer T j.val z) (S.S z)
    ((gate D pm pq).run z (s.win z)) yes

theorem flex_sparse (T : Tagged P bits m q σ r) (s : Schedule q)
    (low : Valid (flexWeights hh S T) D u b) :
    Sparse (flexWeights hh S (FinalTests.tagged (gate D pm pq) s.win T)) s u b := by
  intro z B
  rw [flex_filter pm pq T s z _ (fun _ yes ↦ yes.1)]
  refine le_trans ?_ (flex_actual T low z _ (s.pos z) (s.cap z) B)
  refine mul_le_mul_right (Concentration.Weights.mono _ ?_) _
  exact fun t yes ↦ ⟨(gate_eq D pm pq _ _ _).mp ⟨yes.1.1,yes.2⟩,yes.1.2⟩

theorem raw_actual (A : Phase.Private.Original P bits m σ r)
    (low : Valid (rawWeights hh S A q) D u b) : rare (rawWeights hh S A q) D u b := by
  intro z k _ cap B
  refine le_trans ?_ (low z k cap B)
  refine mul_le_mul_right ?_ _
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  apply blend_mono (Phase.Private.positive r z)
  intro j
  exact Replay.Script.weight (high := Varying.positive q z) (S.K z) (S.e z)
    Data.unchanged (fun _ ↦ rawPlayer q A j.val z) (S.S z)
    (fun _ ↦ Actor.originals_limit q (fix A j.val) z) (Family.space q z) (hh z)
    (fun t run yes ↦ ⟨run.log.toActual,yes⟩)

theorem raw_filter (A : Phase.Private.Original P bits m σ r) (s : Schedule q) (z : Nat)
    (p : Transcript (User (m z)) → Prop) (yes : ∀ t, p t → t.guess = true) :
    (rawWeights hh S (FinalTests.original (gate D pm pq) s.win A) q z (s.win z)).value p =
      (rawWeights hh S A q z (s.win z)).value (fun t ↦ p t ∧ ((gate D pm pq).run z (s.win z) t).value = true) := by
  have : Countable (P z).SK := (S.e z).injective.countable
  have : Countable (P z).DK := (S.key z).injective.countable
  simp only [rawWeights,FinalTests.raw_player,blend]
  refine congrArg (· / _) (sum_congr rfl fun j _ ↦ ?_)
  exact EndFilter.weight (q := q z) (hh z) (S.K z) (S.e z)
    Data.unchanged (s.win z) (fun _ ↦ rawPlayer q A j.val z) (S.S z)
    ((gate D pm pq).run z (s.win z)) yes

theorem raw_sparse (A : Phase.Private.Original P bits m σ r) (s : Schedule q)
    (low : Valid (rawWeights hh S A q) D u b) :
    Sparse (rawWeights hh S (FinalTests.original (gate D pm pq) s.win A) q) s u b := by
  intro z B
  rw [raw_filter pm pq A s z _ (fun _ yes ↦ yes.1)]
  refine le_trans ?_ (raw_actual A low z _ (s.pos z) (s.cap z) B)
  refine mul_le_mul_right (Concentration.Weights.mono _ ?_) _
  exact fun t yes ↦ ⟨(gate_eq D pm pq _ _ _).mp ⟨yes.1.1,yes.2⟩,yes.1.2⟩

end Isolated

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
