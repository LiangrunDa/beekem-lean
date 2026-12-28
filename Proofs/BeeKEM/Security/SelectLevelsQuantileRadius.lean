module

public import Proofs.BeeKEM.Security.SelectLevelsQuantilePatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near)
open TracePlan (required Contains)
open Cover (touched)
open Levels.Retention (Good level want)
open RowBox (CloseTo roof)
open Density (Needed Works Dense)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {B : Nat} {w : Weight}

namespace Quantile

open scoped Classical

variable {X : Type} {D : Finset X} {F : X → Profile m q}

open Replay.Mixed (encode)
open Replay.Nearby (Colors edits change)

variable {L J : Nat} {A : CoveringArray.Table (Coord m q) L} {Y : Fin J → Colors q h}

theorem dense_radius (run : Replay.RealLog q hh k t) (base : w.base = 1)
    (mask : Biased.Covers d R A) (paint : Replay.Nearby.Covers R Y)
    (small : (touched i t.log).card ≤ d*R)
    (yes : Dense (sample (w.seed c)) B k R i t) :
    w.Admits c ((B*(L*J))^32) k R i t ∧ Affordable c ((B*(L*J))^32) k R i t := by
  let : Nonempty (Fin (w.size h)) := ⟨⟨0,w.size_pos h⟩⟩
  obtain ⟨a,b,few,cover⟩ := share_patch hh mask paint small yes
  let p := fun x ↦ change (w.seed c x) (A a) (Y b)
  have dense : Dense (sample p) (B*(L*J)) k 0 i t := cover
  let T := touched i t.log \ Biased.used i t (A a)
  have sub : T ⊆ touched i t.log := sdiff_subset
  have cap : (touched i t.log \ T).card ≤ R := by
    apply le_trans _ few
    apply card_le_card
    intro u mem
    obtain ⟨hu,no⟩ := mem_sdiff.mp mem
    exact not_not.mp fun off ↦ no (mem_sdiff.mpr ⟨hu,off⟩)
  refine from_sample run base dense sub cap ?_
  intro v hv x
  have off : ¬ A a v = true := fun act ↦ (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨sub hv,act⟩)
  exact not_not.mp fun diff ↦ off ((change_iff (c := w.seed c x) (A a) (Y b) v).mp diff)

theorem dense_edits (run : Replay.RealLog q hh k t) (hit : Screen.Accept k i.val t)
    (base : w.base = 1)
    (mask : Biased.Covers d R A) (paint : Replay.Nearby.Covers R Y)
    (enough : q-1 ≤ d*R) (yes : Dense (sample (w.seed c)) B k R i t) :
    w.Admits c ((B*(L*J))^32) k R i t ∧ Affordable c ((B*(L*J))^32) k R i t :=
  dense_radius run base mask paint ((Density.touched_bound run hit).trans enough) yes

end Quantile

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
