module

public import Proofs.BeeKEM.Security.SelectLevelsFocusTail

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

open Attention (Law Focus Diffuse remaining Slowly)
open Finset

variable {W : Law m} {d : Target.Selectors m q} {G : Grouping m q} {p r : PublicEvent m}
    {u : Test m q} {F : Score m} {R : Nat → Nat}

def Tracks (W : Law m) (d : Target.Selectors m q) (p : PublicEvent m) (G : Grouping m q)
    (F : Score m) : Prop :=
  Slowly fun R ↦ Agrees d (portion d p) (tail W d p R) G F

theorem tracks (read : Reads u d p) (add : ∀ z k, Additive (F z k))
    (small : ∀ b, WindowSmall q (variation d (piece d (Attention.sweep W d b) u) G F)) :
    Tracks W d p G F := by
  let f := fun b z k ↦ magnitude (variation d (piece d (Attention.sweep W d b) u) G F)
    z (clipped q z k)
  have bound : ∀ b, UniformSmall (f b) := fun b ↦ (window_iff q _).mpr (small b)
  obtain ⟨U,rise,ok⟩ := slow_limit
    (fun n z k ↦ ∑ b ∈ range (n+1), f b z k)
    (fun n ↦ small_sum (f := f) _ fun b _ ↦ bound b)
  refine ⟨U,rise,fun R _ le ↦ (window_iff q _).mp (ok.mono fun z k pos ↦ ?_)⟩
  simp only [magnitude,distance_eq read W R G z _ (clipped_pos q z pos)
    (clipped_le q z k) (add z _)]
  exact single_le_sum (f := fun b ↦ f b z k) (fun _ _ ↦ bot_le)
    (mem_range.mpr (Nat.lt_succ_of_le (le z)))

theorem Tracks.exists_tail (ok : Tracks W d p G F) :
    ∃ r, (∀ z k t, r z k t → portion d p z k t) ∧ Diffuse W d r ∧
      Agrees d (portion d p) r G F := by
  obtain ⟨U,rise,all⟩ := ok
  exact ⟨_,tail_sub W d p U,diffuse_tail W d p rise,all U rise (fun _ ↦ le_rfl)⟩

theorem Tracks.small (ok : Tracks W d p G F) (dom : ∀ z k, Dominated (F z k) (W z k))
    (focus : Focus W d p) : WindowSmall q (variation d (portion d p) G F) := by
  obtain ⟨r,sub,diffuse,close⟩ := ok.exists_tail
  refine close.iff_small.mpr (variation_of_mass dom ((focus r diffuse).mono ?_) d G)
  exact Attention.mass_mono fun z k _ _ t yes ↦ ⟨(sub z k t yes).2,yes⟩

theorem Tracks.iff_slow (ok : Tracks W d p G F) :
    WindowSmall q (variation d (portion d p) G F) ↔
      Attention.OftenSmall q (fun R ↦ variation d (tail W d p R) G F) := by
  obtain ⟨U,rise,all⟩ := ok
  constructor
  · exact fun small ↦ Attention.Slowly.arbitrary
      ⟨U,rise,fun R grow le ↦ (all R grow le).iff_small.mp small⟩
  intro often
  obtain ⟨R,grow,le,small⟩ := often U rise
  exact (all R grow le).iff_small.mpr small

end Spot

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
