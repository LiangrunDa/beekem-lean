module

public import Proofs.BeeKEM.Security.SelectLevelsFoldTwinPlayers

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

namespace Twin

open Neighborhood (Coord value)
open Common.Pack (Labeling)
open PairCount (traceAt)

variable {tag₀ : PairCount.Side I → Slot Q → Fin l}

variable (Y : I → Pair M) (p : 0 < u) (k : Nat) (tag₀ : PairCount.Side I → Slot Q → Fin l)

def crosses (x y : PairCount.Side I) :=
  ∃ i j, Screen.Accept k i.val (traceAt Y x) ∧ Screen.Accept k j.val (traceAt Y y) ∧
    tag₀ x i = tag₀ y j ∧
    ¬ (TracePlan.required p i (traceAt Y x)).leaves.OutsideWallet (traceAt Y y).log k

def double (v : Fin l × Coord M Q) (x : PairCount.Side I) :=
  ∃ i, Screen.Accept k i.val (traceAt Y x) ∧ tag₀ x i = v.1 ∧
    value (TracePlan.required p i (traceAt Y x)).leaves v.2 = true ∧
    Labeling.permitted k (traceAt Y x) v.2 = false

theorem double_cross (x y : PairCount.Side I)
    (hit : Biclique.Clash (double Y p k tag₀) (double Y p k tag₀) x y) :
    crosses Y p k tag₀ x y := by
  obtain ⟨v,⟨i,h,e,on,_⟩,j,g,f,_,off⟩ := hit
  exact ⟨i,j,h,g,e.trans f.symm,fun ok ↦
    Bool.noConfusion ((Labeling.wallet_iff_permitted.mp ok v.2 on).symm.trans off)⟩

theorem double_obstruction (x : PairCount.Side I) (run : Replay.RealLog Q p k (traceAt Y x))
    (hit : obstruction p Q k (traceAt Y x)) :
    ∃ v, double Y p k tag₀ v x := by
  obtain ⟨i,h,_,no⟩ := hit
  have denied : ¬ (TracePlan.required p i (traceAt Y x)).leaves.OutsideWallet (traceAt Y x).log k :=
    fun safe ↦ no (Cuts.full_of_cover run h ⟨safe,fun _ ↦ id,fun _ ↦ id⟩)
  rw [Labeling.wallet_iff_permitted] at denied
  push Not at denied
  obtain ⟨v,on,off⟩ := denied
  exact ⟨(tag₀ x i,v),i,h,rfl,on,by simpa using off⟩

variable [Fintype I]

noncomputable def allEdges : Finset (PairCount.Side I × PairCount.Side I) := by
  classical
  exact univ.filter fun z ↦ crosses Y p k tag₀ z.1 z.2

theorem sub_edges : edges Y p k tag₀ ⊆ allEdges Y p k tag₀ := by
  classical
  rintro ⟨x,y⟩ mem
  obtain ⟨i,j,hi,hj,eq,no⟩ := (mem_filter.mp mem).2
  exact mem_filter.mpr ⟨mem_univ _,i,j,hi.2,hj.2,eq,no⟩

theorem self_le (run : ∀ x, Replay.RealLog Q p k (traceAt Y x)) (b : Bool) :
    (yes (mark Y (obstruction p Q k) b)).card^2 ≤
      l * (M+1+(Q+1)) * (allEdges Y p k tag₀).card := by
  classical
  let f := double Y p k tag₀
  obtain ⟨T,le⟩ := Biclique.select f f
  rw [Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at le
  have inc : Biclique.edges f f ⊆ allEdges Y p k tag₀ := by
    rintro ⟨x,y⟩ mem
    exact mem_filter.mpr ⟨mem_univ _,double_cross Y p k tag₀ x y ((Biclique.edge_iff ..).mp mem)⟩
  refine le_trans (Nat.pow_le_pow_left ?_ 2) (le.trans (Nat.mul_le_mul_left _ (card_le_card inc)))
  apply card_le_card_of_injOn (fun j ↦ (j,b))
  · intro j hj
    have bad := (marked _ _ _ _).mp (mem_filter.mp hj).2
    obtain ⟨v,both⟩ := double_obstruction Y p k tag₀ (j,b) (run (j,b)) bad
    exact (Biclique.fail_iff ..).mpr (fun ok ↦ (ok v).2 both ((ok v).1 both))
  exact fun _ _ _ _ eq ↦ (Prod.mk.inj eq).1

end Twin

end Panel

end Census

end Choice

end Local

end Certificates

end UniformTests

end Supported

end Transfer

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
