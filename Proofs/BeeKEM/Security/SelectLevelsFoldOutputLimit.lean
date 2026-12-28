module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOutputMass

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

namespace Transfer

open Survives (Safe Fixed)
open Phase.Private.Window
variable {D : Condition m q} {s : Schedule q}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k : Nat}

open Survives.Position (record)
open Cost (Tick ViewBound scanBound scan_poly)

variable {E : Condition m q} {u v : Many.Test m q}

namespace Output

open Attention (Law)
open Cutoff (vote)
open Many.Trees.Signed.Leaf.Pack.Column (flex_weight raw_weight)
open Pinned (selectFlex selectRaw)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

variable {F : Nat → Trials m} {w : Schedule q} {a b : Nat}

noncomputable def flexGap (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (C : FlexCase P bits m q) (w : Schedule q) (z : Nat) : ℝ≥0∞ :=
  magnitude (Many.flexGap hh S C.player (vote m)) z (w.win z)

theorem flex_eq {C : FlexCase P bits m q}
    (yes : Many.Isolated.FlexYes hh S w u C.player) (z : Nat) :
    flexGap hh S C w z = flexKI S hh C.player z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.flex_eq,flexGap,magnitude,magnitude,yes.rate]

def FlexLimit (hh : ∀ z, 0 < h z) (S : Setup P bits) (F : Nat → Trials m) (u : Many.Test m q) :=
  ∀ (d : Target.Selectors m q) (w : Schedule q) (a : Nat), ∃ b : Nat, 1 ≤ b ∧
    ∀ C : FlexCase P bits m q, C.d = d →
      Many.Isolated.FlexYes hh S w (active u (loud a (flexGap hh S C w))) C.player →
      Sparse (F b) w (Many.flexWeights hh S C.player) b (flexGap hh S C w) →
      ∃ N, Many.Isolated.FlexYes hh S w (early m q N) C.player

theorem flex_limit (test : FlexTarget hh S u) : FlexLimit hh S F u := by
  intro d w a
  refine ⟨1,le_rfl,fun C _ yes _ ↦ ?_⟩
  have base : Many.Isolated.FlexYes hh S w u C.player := by
    intro z j bit ω t ht
    obtain ⟨i,hit,good,_⟩ := yes z j bit ω ht
    exact ⟨i,hit,good⟩
  obtain ⟨N,small⟩ := test C w base a
  refine ⟨N,?_⟩
  intro z j bit ω t ht
  obtain ⟨i,hit,_,big⟩ := yes z j bit ω ht
  exact ⟨i,hit,lt_of_not_ge fun late ↦ big.not_ge (small z late)⟩

noncomputable def rawGap (hh : ∀ z, 0 < h z) (S : Setup P bits)
    (C : RawCase P bits m q) (w : Schedule q) (z : Nat) : ℝ≥0∞ :=
  magnitude (Many.rawGap hh S C.player q (vote m)) z (w.win z)

theorem raw_eq {C : RawCase P bits m q}
    (yes : Many.Isolated.RawYes hh S w u C.player) (z : Nat) :
    rawGap hh S C w z = rawKI S hh C.player q z (w.win z) := by
  have : ∀ z, Countable (P z).SK := fun z ↦ (S.e z).injective.countable
  have : ∀ z, Countable (P z).DK := fun z ↦ (S.key z).injective.countable
  rw [Phase.Private.raw_eq,rawGap,magnitude,magnitude,yes.rate]

def RawLimit (hh : ∀ z, 0 < h z) (S : Setup P bits) (F : Nat → Trials m) (u : Many.Test m q) :=
  ∀ (d : Target.Selectors m q) (w : Schedule q) (a : Nat), ∃ b : Nat, 1 ≤ b ∧
    ∀ C : RawCase P bits m q, C.d = d →
      Many.Isolated.RawYes hh S w (active u (loud a (rawGap hh S C w))) C.player →
      Sparse (F b) w (Many.rawWeights hh S C.player q) b (rawGap hh S C w) →
      ∃ N, Many.Isolated.RawYes hh S w (early m q N) C.player

theorem raw_limit (test : RawTarget hh S u) : RawLimit hh S F u := by
  intro d w a
  refine ⟨1,le_rfl,fun C _ yes _ ↦ ?_⟩
  have base : Many.Isolated.RawYes hh S w u C.player := by
    intro z j bit ω t ht
    obtain ⟨i,hit,good,_⟩ := yes z j bit ω ht
    exact ⟨i,hit,good⟩
  obtain ⟨N,small⟩ := test C w base a
  refine ⟨N,?_⟩
  intro z j bit ω t ht
  obtain ⟨i,hit,_,big⟩ := yes z j bit ω ht
  exact ⟨i,hit,lt_of_not_ge fun late ↦ big.not_ge (small z late)⟩

end Output

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
