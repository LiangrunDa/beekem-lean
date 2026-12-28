module

public import Proofs.BeeKEM.Security.SelectLevelsFoldCloudWeight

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

open Cutoff (vote)
variable {S : Setup P bits} {hh : ∀ z, 0 < h z} (pm : PolyBound m) (pq : PolyBound q)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

def FlexHard (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q) (u : Test m q) (b : Nat)
    (T : Tagged P bits m q σ r) :=
  FlexYes hh S s u T ∧ Sparse (flexWeights hh S T) s u b

theorem FlexHard.rate (ok : FlexHard hh S s u b T) (z : Nat) :
    flexKI S hh T z (s.win z) = magnitude (flexGap hh S T (vote m)) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,magnitude,ok.1.rate,magnitude]

theorem flex_gate (T : Tagged P bits m q σ r) (s : Schedule q)
    (C : Covers D u) (low : Valid (flexWeights hh S T) D u b) :
    FlexHard hh S s u b (FinalTests.tagged (gate D pm pq) s.win T) ∧
      ∀ z, flexGap hh S (FinalTests.tagged (gate D pm pq) s.win T) (vote m) z (s.win z) =
        flexGap hh S T (excluded D) z (s.win z) := by
  have yes := flex_yes (hh := hh) (S := S) pm pq C s T
  exact ⟨⟨yes,flex_sparse pm pq T s low⟩,fun z ↦
    (yes.rate z).symm.trans (flex_gated pm pq D s T z)⟩

include pm pq in
theorem flex_books (T : Tagged P bits m q σ r) (b : Nat) (C : ∃ D : Library m q, Covers D u) :
    ∃ D : Library m q, Covers D u ∧ Valid (flexWeights hh S T) D u b := by
  obtain ⟨D,cover⟩ := C
  exact refine_book cover pm pq _ b

def RawHard (hh : ∀ z, 0 < h z) (S : Setup P bits) (s : Schedule q) (u : Test m q) (b : Nat)
    (A : Phase.Private.Original P bits m σ r) :=
  RawYes hh S s u A ∧ Sparse (rawWeights hh S A q) s u b

theorem RawHard.rate (ok : RawHard hh S s u b A) (z : Nat) :
    rawKI S hh A q z (s.win z) = magnitude (rawGap hh S A q (vote m)) z (s.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,magnitude,ok.1.rate,magnitude]

theorem raw_gate (A : Phase.Private.Original P bits m σ r) (s : Schedule q)
    (C : Covers D u) (low : Valid (rawWeights hh S A q) D u b) :
    RawHard hh S s u b (FinalTests.original (gate D pm pq) s.win A) ∧
      ∀ z, rawGap hh S (FinalTests.original (gate D pm pq) s.win A) q (vote m) z (s.win z) =
        rawGap hh S A q (excluded D) z (s.win z) := by
  have yes := raw_yes (hh := hh) (S := S) pm pq C s A
  exact ⟨⟨yes,raw_sparse pm pq A s low⟩,fun z ↦
    (yes.rate z).symm.trans (raw_gated pm pq D s A z)⟩

include pm pq in
theorem raw_books (A : Phase.Private.Original P bits m σ r) (b : Nat) (C : ∃ D : Library m q, Covers D u) :
    ∃ D : Library m q, Covers D u ∧ Valid (rawWeights hh S A q) D u b := by
  obtain ⟨D,cover⟩ := C
  exact refine_book cover pm pq _ b

end Isolated

end Many

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
