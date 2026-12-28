module

public import Proofs.BeeKEM.Security.SelectLevelsHistogramsRepair

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense)
open LayerCuts (sampleSet)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {d r k B : Nat} {c : Seed m q h}

variable {α : Type} {F : α → Seed m q h}

abbrev Book (m q h d r : Nat) := Shape m q d × Patch q h r

def price (m q h d r : Nat) := (m+2)^2 * (q+2)^(d+1) * ((q+1)*(h+1))^r

theorem book_card (m q h d r : Nat) : Fintype.card (Book m q h d r) = price m q h d r := by
  unfold Book
  rw [Fintype.card_prod,shape_card,patch_card,price]

noncomputable def page (b : Book m q h d r) : Group m q → Seed m q h :=
  repair b.2 ∘ orbit (representative b.1)

noncomputable def universal (m q h d r : Nat) : Book m q h d r × Group m q → Seed m q h :=
  Intervals.mix page

theorem universal_symmetric (m q h d r : Nat) :
    symmetric (universal m q h d r) := by
  intro g
  refine ⟨fun u ↦ ((u.1.1,move g u.1.2),u.2*g),?_,?_⟩
  · rintro ⟨⟨s,p⟩,a⟩ ⟨⟨v,w⟩,b⟩ eq
    obtain ⟨l,rg⟩ := Prod.mk.inj eq
    obtain ⟨le,re⟩ := Prod.mk.inj l
    exact Prod.ext (Prod.ext le (move_injective g re)) (mul_right_cancel rg)
  rintro ⟨⟨s,p⟩,a⟩
  exact repair_move g p (act a (representative s))

theorem universal_dense [Fintype α] [Nonempty α]
    (run : Replay.RealLog q hh k t) (few : (Strata.above hh i t d).card ≤ r)
    (sym : symAt d F) (hit : Dense F B k 0 i t) :
    Dense (universal m q h d r) (price m q h d r * B) k 0 i t := by
  obtain ⟨s,ok⟩ := some_shape sym _ (repaired_dense run few hit)
  rw [← book_card]
  exact Intervals.mix_dense (f := page) (y := (s,fixes hh i t d r)) ok

theorem price_pos (m q h d r : Nat) : 0 < price m q h d r := by
  unfold price
  positivity

theorem universal_orbit [Fintype α] [Nonempty α]
    (run : Replay.RealLog q hh k t) (few : (Strata.above hh i t d).card ≤ r)
    (sym : symAt d F) (hit : Dense F B k 0 i t) :
    ∃ c : Seed m q h, Dense (orbit c) (price m q h d r * B) k 0 i t :=
  orbit_iff.mp ⟨_,inferInstance,inferInstance,_,universal_symmetric m q h d r,
    universal_dense run few sym hit⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Histograms
