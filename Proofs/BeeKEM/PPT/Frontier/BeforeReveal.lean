module

public import Proofs.BeeKEM.PPT.Frontier.BeforeFee
public import Proofs.BeeKEM.PPT.Frontier.BeforeSeen

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Before

open Finset
open Neighborhood (Coord)
variable {M Q k h : Nat} {hh : 0 < h} {t : Transcript (User M)}

def extra (Q k : Nat) (t : Transcript (User M)) :=
  Exposure.revealed Q k t \ visit Q (early t)

theorem decompose (run : Replay.RealLog Q hh k t) (pos : 0 < k) :
    visit Q (early t) ∪ extra Q k t = Exposure.revealed Q k t ∧
      (extra Q k t).card ≤ k * later t := by
  obtain ⟨E,bound,eq⟩ := split_fee run pos (fun mem ↦ no_update run mem)
  unfold extra
  rw [← eq]
  constructor
  · ext a
    simp only [mem_union,mem_sdiff]
    tauto
  · refine (card_le_card ?_).trans bound
    intro c hc
    exact (mem_union.mp (mem_sdiff.mp hc).1).resolve_left (mem_sdiff.mp hc).2

def ofRevealed (A : Finset (Coord M Q)) : Mask M Q where
  initial u := decide (Sum.inl u ∉ A)
  row j := decide (Sum.inr j ∉ A)

theorem mask (t : Transcript (User M)) (k Q : Nat) :
    ofRevealed (Exposure.revealed Q k t) = Training.allowed Q k t := by
  have eq (c : Coord M Q) :
      decide (c ∉ Exposure.revealed Q k t) = Common.Pack.Labeling.permitted k t c := by
    rw [Bool.eq_iff_iff,decide_eq_true_eq,Exposure.revealed_iff]
    simp
  unfold ofRevealed Training.allowed
  exact congrArg₂ Mask.mk (funext fun u ↦ eq (.inl u)) (funext fun j ↦ eq (.inr j))

end Before

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
