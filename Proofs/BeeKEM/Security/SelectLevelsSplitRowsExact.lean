module

public import Proofs.BeeKEM.Security.SelectLevelsSplitRowsOrders

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Cover (touched)
open Replay.Mixed (Seed encode)
open LeafChoice (blocked)
open TracePlan (required)
open Names (mandatory mask)
open Intervals (bias bill sample mix)
open RowBox (roof)
open Density (Dense)
open Levels.Retention (want level Good)

variable {i j : Slot q} {hh : 0 < h} {k B L r : Nat} {t : Transcript (User m)}
    {A : Finset (User m)} {w : Intervals.Weight} {c : Seed m q h}
    {α : Type} [Fintype α]

open Intervals (support)

theorem charge_le {M N : Profile m q} {E : Evidence m q h}
    (lo : TracePlan.Contains N M) (same : N.keep = M.keep) :
    charge E N (positions i t) ≤ charge E M (positions i t) := by
  let T := positions i t
  have supp : support N T = support M T := by
    apply filter_congr
    intro a mem
    obtain ⟨j,_,rfl⟩ := mem_map.mp mem
    change 0 < N.keep j ↔ 0 < M.keep j
    rw [same]
  refine le_trans ?_ (Intervals.bill_mono (RowBox.roof_mono E lo)
    (c := column h M T) (fun _ _ ↦ le_rfl))
  have eq : column h N T = column h M T := by
    simp only [column,Intervals.cap,Intervals.peak,same]
  change bill (column h N T) N (roof E N) T ≤ bill (column h M T) M (roof E N) T
  simp only [bill,Intervals.choice,supp,Lineage.volume,same,eq,le_refl]

theorem extend (good : Good (Evidence.byLog q h k t) i (required hh i t))
    (fits : Names.Covers hh k i t (mask A)) (low : rowFee hh k i t ≤ B) :
    fitsAt q h k B i t A := by
  let M : Profile m q := ⟨mask A,(required hh i t).keep⟩
  have ok : Good (Evidence.byLog q h k t) i M :=
    ⟨Names.replace good.1 rfl fits,good.2⟩
  have inc : TracePlan.Contains M (required hh i t) := ⟨fits.1,fun _ ↦ le_rfl⟩
  exact ⟨M,ok,rfl,(charge_le inc rfl).trans low⟩

theorem qualified_eq (good : Good (Evidence.byLog q h k t) i (required hh i t))
    (low : rowFee hh k i t ≤ B) : qualified q h k B i t =
      Separator.orders (mandatory hh i t ∪ blocked k t) (mandatory hh i t) := by
  apply Subset.antisymm (subset good)
  intro p mem
  obtain ⟨a,eq⟩ := Separator.mem_orders.mp mem
  exact mem_qualified.mpr ⟨a,extend good (Names.covers_iff.mpr
    ((Separator.of_inter (separated good)).mp eq)) low⟩

theorem exact_count (good : Good (Evidence.byLog q h k t) i (required hh i t))
    (low : rowFee hh k i t ≤ B) :
    separation hh k i t * (qualified q h k B i t).card = Fintype.card (Separator.Order m) := by
  rw [qualified_eq good low]
  have eq := Separator.count
    (show mandatory hh i t ⊆ mandatory hh i t ∪ blocked k t from subset_union_left)
  rw [card_union_of_disjoint (separated good)] at eq
  exact eq

theorem enough_iff (good : Good (Evidence.byLog q h k t) i (required hh i t))
    (low : rowFee hh k i t ≤ B) :
    enough q h k L B i t ↔ separation hh k i t ≤ L :=
  ⟨separation_le good,fun le ↦ (exact_count good low).ge.trans (Nat.mul_le_mul_right _ le)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SplitRows
