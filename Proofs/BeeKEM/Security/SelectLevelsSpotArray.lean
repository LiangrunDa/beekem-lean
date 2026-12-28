module

public import Proofs.BeeKEM.Security.SelectLevelsSpotAdditive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

namespace Spot

open Attention (eligible serves noEdit)
open Replay.Nearby (Deck Near)
open Cost (Tick ViewBound)

abbrev Score (m : Nat → Nat) :=
  ∀ z, Nat → (Transcript (User (m z)) → Prop) → ℝ

variable (d : Target.Selectors m q) (p : PublicEvent m) (G : Grouping m q) (F : Score m)

noncomputable def component (z k : Nat) (j : Fin (G.size z)) : ℝ :=
  F z k (fun t ↦ p z k t ∧ label d G z k t = j)

noncomputable def variation : Amount :=
  fun z k ↦ ∑ j, |component d p G F z k j|

noncomputable def flags : Flags G :=
  fun z k ↦ sign (component d p G F z k)

variable (C : References m q) (u : Test m q)

noncomputable def pool (b : Bool) : Test m q :=
  byLabel d u G (flags d (piece d C u) G F) b

theorem variation_eq (z k : Nat) (add : Additive (F z k)) :
    variation d (piece d C u) G F z k =
      F z k (piece d C (pool d G F C u true) z k) -
      F z k (piece d C (pool d G F C u false) z k) := by
  rw [pool,pool,piece_byLabel,piece_byLabel]
  exact add.variation (piece d C u z k) (label d G z k)

theorem variation_small (add : ∀ z k, Additive (F z k))
    (ok : ∀ b, WindowSmall q (fun z k ↦ F z k (piece d C (pool d G F C u b) z k))) :
    WindowSmall q (variation d (piece d C u) G F) := by
  obtain ⟨a,sa,ha⟩ := ok true
  obtain ⟨b,sb,hb⟩ := ok false
  refine ⟨_,sa.add sb,fun z k pos le ↦ ?_⟩
  rw [variation_eq d G F C u z k (add z k)]
  exact (ENNReal.ofReal_le_ofReal (abs_sub _ _)).trans
    (ENNReal.ofReal_add_le.trans (add_le_add (ha z k pos le) (hb z k pos le)))

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
