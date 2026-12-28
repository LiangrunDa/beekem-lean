module

public import Proofs.BeeKEM.Security.SelectLevelsFoldSignedMenu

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

variable {D₀ : Book M Q l} {y : Transcript (User M)}

variable {J : Nat → Type} {Z : ∀ z, Nat → J z → Pair (m z)} [∀ z, Fintype (J z)]

variable {W : Attention.Law m}

noncomputable def flags (Y : I → Pair M) (p : 0 < u) (k : Nat)
    (D : Book M Q l) : Bool → I → Bool :=
  Census.mark Y (omitted p k D)

theorem flags_iff (j : I) (b : Bool) :
    flags Y p k D₀ b j = true ↔ ∃ i : Slot Q, Screen.Accept k i.val (Y j b) ∧
      ¬∃ r, ∀ a bit, request p k i (Y j b) a bit → D₀ r a = bit :=
  Census.marked Y (omitted p k D₀) b j

theorem on_both (run : ∀ j b, Replay.RealLog Q p k (Y j b)) :
    Census.mark Y ((plan D₀).rest p k) = flags Y p k D₀ := by
  funext b j
  rw [Bool.eq_iff_iff,Census.marked,flags_iff]
  exact rest_iff (run j b)

theorem estimate (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (ok : Choice.Uniform g q) (run : Realized q Z)
    (H : ∀ z k, Census.Exact (bits z) (Z z k) (W z k) (g z k)) :
    ∃ ε, Negligible ε ∧ ∀ z k, 1 ≤ k → k ≤ q z+2 →
      ∀ D : Book (m z) (q z) (L z),
        ENNReal.ofReal |g z k (Game.Accept k true) -
          margin (flags (Z z k) (Varying.positive q z) k D)| ≤ ε z := by
  obtain ⟨R,grow,ε,sm,cmp⟩ := ok
  obtain ⟨d,t,bound⟩ := price_poly pm pq pl
  obtain ⟨v,high⟩ := grow.2.2 d
  let N := max 1 (max t v)
  refine ⟨fun z ↦ if N ≤ z then ε z else ⊤,?_,?_⟩
  · intro a
    obtain ⟨b,late⟩ := sm a
    refine ⟨max N b,fun z hz ↦ ?_⟩
    dsimp only
    rw [ite_eq_left (max_le_iff.mp hz).1]
    exact late z (max_le_iff.mp hz).2
  intro z k pos cap D
  dsimp only
  split
  · rename_i hn
    obtain ⟨hz,ht⟩ := max_le_iff.mp hn
    obtain ⟨ht,hv⟩ := max_le_iff.mp ht
    have le := (bound z ht).trans (Nat.pow_le_pow_right hz (high z hv))
    have real := PairCount.real run (fun z k ↦ (H z k).covered)
    have eq := on_both (D₀ := D) (Y := Z z k) (p := Varying.positive q z) (k := k)
      (fun j b ↦ real z k (j,b))
    rw [← eq,← (H z k).signed]
    exact Choice.single (cmp z k pos cap) (Nat.one_le_pow _ _ hz) ((plan D).pad le)
  exact le_top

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
