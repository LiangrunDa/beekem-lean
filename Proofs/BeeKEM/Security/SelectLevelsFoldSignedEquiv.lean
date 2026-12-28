module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignedEstimate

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

namespace Supported

open Storage.Many (Follows follows)

namespace UniformTests

namespace Certificates

namespace Local

open Wide.Select.Meter (Classifier)

variable {M Q n c : Nat} {F H : EndFilter.Test (User M)} {part : Partition M Q n}
    {g : Score m} {δ : ℝ≥0∞}

namespace Choice

open Finset
variable {u l : Nat} {p : 0 < u} {tag : Partition M Q l}
    {B : Fin l → Menu M Q c}

namespace Census

open Phase.Learning Phase.Learning.BatchFit.Prune
open Lottery.Retry (mean)
open Tally (yes portion margin)
open Joint (Pair)
variable {I : Type}

namespace Panel

open Adaptive (Encoder)
open Adaptive.CommonBits (BitsAt Pattern)
open PartialCover (Directory)

variable {N w b d : Nat} {Y : I → Pair M} {a : Transcript (User M) → Prop}
    {C : Fin w → Encoder M Q N} {t : Transcript (User M)} {i : Slot Q}

namespace Counters

open RunBook.Restriction.Personal (Addr request policy preserved fit_iff)
open PairCount (traceAt)
open Twin.Rank (score sample_iff)
open Branching (fits)
variable {U : I → Transcript (User M)} {e : Nat} {allHits : Bool}
    {B₁ : Fin l → Addr M Q → Bool} {D₁ : Finset (Addr M Q → Bool)}

namespace Difference

open RunBook.Restriction
open RunBook.Restriction.Personal (some_cut)

open Branching

variable [Fintype I] {D₀ : Book M Q l} {y : Transcript (User M)}

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)} [∀ z, Fintype (J z)]

variable {W : Attention.Law m}

def within (Y : I → Pair M) (p : 0 < u) (k : Nat) (D : Book M Q l) (n : Nat) :=
  n * Tally.distance (flags Y p k D) ≤ Fintype.card I

def Every (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ L, PolyBound L → ∀ d : Nat, ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∀ D : Book (m z) (q z) (L z), within (Z z k) (Varying.positive q z) k D (z^d)

def One (q : Nat → Nat) (Z : ∀ z, Nat → J z → Pair (m z)) :=
  ∀ d : Nat, ∃ L, PolyBound L ∧ ∃ t, ∀ z ≥ t, ∀ k, 1 ≤ k → k ≤ q z+2 →
    ∃ D : Book (m z) (q z) (L z), within (Z z k) (Varying.positive q z) k D (z^d)

theorem Every.one (all : Every q Z) : One q Z := by
  intro d
  obtain ⟨t,ok⟩ := all _ (PolyBound.const 1) d
  exact ⟨_,PolyBound.const 1,t,fun z hz k pos cap ↦
    ⟨fun _ _ ↦ false,ok z hz k pos cap _⟩⟩

private theorem triangle (x y : ℝ) :
    ENNReal.ofReal |x| ≤ ENNReal.ofReal |y| + ENNReal.ofReal |x-y| := by
  have le := abs_add_le y (x-y)
  rw [add_sub_cancel] at le
  exact (ENNReal.ofReal_le_ofReal le).trans ENNReal.ofReal_add_le

variable (pm : PolyBound m) (pq : PolyBound q)
    (ok : Choice.Uniform g q) (run : Realized q Z)
    (exactly : ∀ z k, Census.Exact (bits z) (Z z k) (W z k) (g z k))
    (cards : ∀ z, 0 < Fintype.card (J z))

include pm pq ok run exactly cards

theorem necessary (low : WindowSmall q (fun z k ↦ g z k (Game.Accept k true))) :
    Every q Z := by
  rw [← window_iff] at low
  intro L pl a
  obtain ⟨ε,small,le⟩ := estimate pm pq pl ok run exactly
  have err : Accuracy (a+1) (fun z _ ↦ ε z) := by
    obtain ⟨t,late⟩ := small (a+1)
    exact ⟨t,fun z hz _ _ ↦ late z hz⟩
  obtain ⟨t,late⟩ := (low.accuracy (a+1)).add err
  refine ⟨t,fun z hz k pos cap D ↦ (Tally.numeric _ (cards z) z a).mp ?_⟩
  have step := triangle (margin (flags (Z z k) (Varying.positive q z) k D))
    (g z k (Game.Accept k true))
  rw [abs_sub_comm] at step
  have h := late z hz k pos
  simp only [magnitude,show clipped q z k = k from min_eq_left cap] at h
  exact (mul_le_mul_right (step.trans (add_le_add le_rfl (le z k pos cap D))) _).trans h

theorem sufficient (some : One q Z) :
    WindowSmall q (fun z k ↦ g z k (Game.Accept k true)) := by
  rw [← window_iff,UniformSmall.iff_accuracy]
  intro a
  obtain ⟨L,pl,t,late⟩ := some (a+1)
  obtain ⟨ε,small,le⟩ := estimate pm pq pl ok run exactly
  have err : Accuracy (a+1) (fun z _ ↦ ε z) := by
    obtain ⟨b,small⟩ := small (a+1)
    exact ⟨b,fun z hz _ _ ↦ small z hz⟩
  obtain ⟨b,half⟩ := err.half
  refine ⟨max 2 (max b t),fun z hz k pos ↦ ?_⟩
  obtain ⟨two,rest⟩ := max_le_iff.mp hz
  obtain ⟨hb,ht⟩ := max_le_iff.mp rest
  let j := clipped q z k
  have hj := clipped_pos q z pos
  have cap := clipped_le q z k
  obtain ⟨D,good⟩ := late z ht j hj cap
  let x := margin (flags (Z z j) (Varying.positive q z) j D)
  have low : (z : ℝ≥0∞)^a * ENNReal.ofReal |x| ≤ 1/2 := by
    apply (ENNReal.le_div_iff_mul_le (.inr one_ne_zero) (.inl ENNReal.ofNat_ne_top)).mpr
    refine (mul_le_mul_right (show (2 : ℝ≥0∞) ≤ z by exact_mod_cast two) _).trans ?_
    rw [mul_right_comm,← pow_succ]
    exact (Tally.numeric _ (cards z) z (a+1)).mpr good
  have step := (triangle (g z j (Game.Accept j true)) x).trans
    (add_le_add le_rfl (le z j hj cap D))
  refine (mul_le_mul_right step _).trans ?_
  rw [mul_add]
  exact (add_le_add low (half z hb k pos)).trans_eq (ENNReal.add_halves _)

theorem every_iff :
    WindowSmall q (fun z k ↦ g z k (Game.Accept k true)) ↔ Every q Z :=
  ⟨necessary pm pq ok run exactly cards,fun h ↦ sufficient pm pq ok run exactly cards h.one⟩

theorem one_iff :
    WindowSmall q (fun z k ↦ g z k (Game.Accept k true)) ↔ One q Z :=
  ⟨fun h ↦ (necessary pm pq ok run exactly cards h).one,sufficient pm pq ok run exactly cards⟩

end Difference

end Counters

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
