module

public import Proofs.BeeKEM.Security.SelectLevelsFoldOutputLimit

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

variable {F : Trials m} {a b : Nat}

include pq in
theorem flex_precise (C : FlexCase P bits m q) (w : Schedule q)
    (yes : Many.Isolated.FlexYes hh S w u C.player)
    (test : ∀ B : FlexCase P bits m q, B.d = C.d →
      Many.Isolated.FlexYes hh S w (active u (loud a (flexGap hh S B w))) B.player →
      Sparse F w (Many.flexWeights hh S B.player) b (flexGap hh S B w) →
      ∃ N, Many.Isolated.FlexYes hh S w (early m q N) B.player)
    (low : ∀ (z : Nat) j, (z : ℝ≥0∞)^(a*b+b) *
      (Many.flexWeights hh S C.player z (w.win z)).value
        (fun t ↦ t.guess = true ∧ F.hit z (w.win z) j t) ≤ 1) :
    Pinned.Precise w a (flexKI S hh C.player) := by
  let p := enable a (flexGap hh S C w)
  let gate := switch m q p
  let B := selectFlex pq w gate C
  have keep : Many.Isolated.FlexYes hh S w u B.player := flex_keep (C := C) pq w yes gate
  have same (z : Nat) (on : p z = true) : flexGap hh S B w z = flexGap hh S C w z := by
    rw [flex_eq (C := B) keep,flex_eq (C := C) yes]
    exact flex_on pq C w on
  have high : Many.Isolated.FlexYes hh S w (active u (loud a (flexGap hh S B w))) B.player := by
    apply flex_select (C := C) pq w yes gate
    intro z _ on
    unfold loud
    rw [same z on]
    exact (enabled.mp on).2
  have spread : Sparse F w (Many.flexWeights hh S B.player) b (flexGap hh S B w) :=
    rescaled F w (Many.flexWeights hh S C.player) a b _ low same
      (flex_weight C.player gate w)
  obtain ⟨N,stop⟩ := test B rfl high spread
  refine ⟨max 1 N,fun z hz ↦ ?_⟩
  obtain ⟨pos,late⟩ := max_le_iff.mp hz
  by_contra! big
  have on : p z = true :=
    enabled.mpr ⟨pos,by rw [loud,flex_eq (C := C) yes]; exact big⟩
  have zero : flexKI S hh C.player z (w.win z) = 0 :=
    (flex_on (hh := hh) (S := S) pq C w on).symm.trans (flex_stop (C := B) stop late)
  rw [zero,mul_zero] at big
  exact (not_lt_of_ge zero_le) big

include pq in
theorem raw_precise (C : RawCase P bits m q) (w : Schedule q)
    (yes : Many.Isolated.RawYes hh S w u C.player)
    (test : ∀ B : RawCase P bits m q, B.d = C.d →
      Many.Isolated.RawYes hh S w (active u (loud a (rawGap hh S B w))) B.player →
      Sparse F w (Many.rawWeights hh S B.player q) b (rawGap hh S B w) →
      ∃ N, Many.Isolated.RawYes hh S w (early m q N) B.player)
    (low : ∀ (z : Nat) j, (z : ℝ≥0∞)^(a*b+b) *
      (Many.rawWeights hh S C.player q z (w.win z)).value
        (fun t ↦ t.guess = true ∧ F.hit z (w.win z) j t) ≤ 1) :
    Pinned.Precise w a (rawKI S hh C.player q) := by
  let p := enable a (rawGap hh S C w)
  let gate := switch m q p
  let B := selectRaw pq w gate C
  have keep : Many.Isolated.RawYes hh S w u B.player := raw_keep (C := C) pq w yes gate
  have same (z : Nat) (on : p z = true) : rawGap hh S B w z = rawGap hh S C w z := by
    rw [raw_eq (C := B) keep,raw_eq (C := C) yes]
    exact raw_on pq C w on
  have high : Many.Isolated.RawYes hh S w (active u (loud a (rawGap hh S B w))) B.player := by
    apply raw_select (C := C) pq w yes gate
    intro z _ on
    unfold loud
    rw [same z on]
    exact (enabled.mp on).2
  have spread : Sparse F w (Many.rawWeights hh S B.player q) b (rawGap hh S B w) :=
    rescaled F w (Many.rawWeights hh S C.player q) a b _ low same
      (raw_weight C.player gate w)
  obtain ⟨N,stop⟩ := test B rfl high spread
  refine ⟨max 1 N,fun z hz ↦ ?_⟩
  obtain ⟨pos,late⟩ := max_le_iff.mp hz
  by_contra! big
  have on : p z = true :=
    enabled.mpr ⟨pos,by rw [loud,raw_eq (C := C) yes]; exact big⟩
  have zero : rawKI S hh C.player q z (w.win z) = 0 :=
    (raw_on (hh := hh) (S := S) pq C w on).symm.trans (raw_stop (C := B) stop late)
  rw [zero,mul_zero] at big
  exact (not_lt_of_ge zero_le) big

end Output

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
