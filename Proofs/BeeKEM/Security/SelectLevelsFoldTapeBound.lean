module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTapeBest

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
variable {I : Type} [Fintype I]

abbrev Plans (m q L : Nat → Nat) := ∀ z, Nat → Plan (m z) (q z) (L z)

def Optimal (W : Attention.Law m) (g : Score m) (D : Plans m q L) : Prop :=
  ∀ z k, Best (W z k) (g z k) (Varying.positive q z) k (D z k)

def rest (D : Plans m q L) : PublicEvent m :=
  fun z k ↦ (D z k).rest (Varying.positive q z) k

variable {J : Nat → Type} [∀ z, Fintype (J z)]
    {Z : ∀ z, Nat → J z → Pair (m z)} {W : Attention.Law m}

theorem optimal (H : ∀ z k, Exact (bits z) (Z z k) (W z k) (g z k))
    (pos : ∀ z, 1 ≤ L z) : ∃ D : Plans m q L, Optimal W g D := by
  choose D best using fun z k ↦ (H z k).best (Varying.positive q z) (q z) k (pos z)
  exact ⟨D,best⟩

theorem shift (pl : PolyBound L) (D : Plans m q L) (ok : Uniform g q) :
    WindowSmall q (fun z k ↦ g z k (Game.Accept k true)) ↔
    WindowSmall q (fun z k ↦ g z k (rest D z k)) := by
  obtain ⟨R,grow,ε,sm,cmp⟩ := ok
  obtain ⟨d,t,bound⟩ := pl
  obtain ⟨v,high⟩ := grow.2.2 d
  let N := max 1 (max t v)
  have diff : WindowSmall q (fun z k ↦ g z k (Game.Accept k true) - g z k (rest D z k)) := by
    refine ⟨fun z ↦ if N ≤ z then ε z else ⊤,?_,?_⟩
    · intro a
      obtain ⟨b,late⟩ := sm a
      refine ⟨max N b,fun z hz ↦ ?_⟩
      dsimp only
      rw [ite_eq_left (max_le_iff.mp hz).1]
      exact late z (max_le_iff.mp hz).2
    intro z k pos cap
    dsimp only
    split
    · rename_i hn
      obtain ⟨hz,ht⟩ := max_le_iff.mp hn
      obtain ⟨ht,hv⟩ := max_le_iff.mp ht
      have le := (bound z ht).trans (Nat.pow_le_pow_right hz (high z hv))
      exact single (cmp z k pos cap) (Nat.one_le_pow _ _ hz) ((D z k).pad le)
    exact le_top
  exact WindowSmall.iff_of_error (err := fun z k ↦
    |g z k (Game.Accept k true) - g z k (rest D z k)|)
    (by simpa only [WindowSmall,abs_abs] using diff) (fun _ _ _ _ ↦ le_rfl)

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
