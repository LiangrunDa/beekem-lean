module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesChains

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open Levels.Retention (Good)
open TracePlan (required)
open Density (Dense Serves)
open Histograms (Group Shape shape act symmetric orbit representative)
open Cover (touched)

variable {t : Transcript (User m)} {i j : Slot q} {hh : 0 < h}
    {a b r k B R L W : Nat} {c : Seed m q h}

open Levels.Retention (meet asProfile level want)
open RowBox (changes)
open TracePlan (Contains)

variable {E : Evidence m q h} {A : User m → Bool} {M N : Profile m q}
    {l v : Fin (h+1)}

local notation "M₀" => required hh i t
local notation "D" => Evidence.byLog q h k t
local notation "T₀" => touched i t.log
local notation "P₀" => encode i c
local notation "N₀" => ceiling (D) A

open Levels.Retention.Pairing (Matching)
open Strata (apart outside)

variable {G : Finset (Slot q × Slot q)} {S : Finset (Slot q)}

variable {α : Type} [Fintype α] {F : α → Seed m q h} {u : α}

variable {p : Slot q → Slot q → Prop} {e : Slot q × Slot q}

theorem group_outliers (sym : symmetric F) (run : Replay.RealLog q hh k t)
    (A : User m → Bool) (r R : Nat) (i : Slot q) :
    2^(R+1) * ((outliers hh F r k R i t).filter fun u ↦ (F u).1 = A).card ≤
      (grouped F A).card := by
  by_cases ne : ((outliers hh F r k R i t).filter fun u ↦ (F u).1 = A).Nonempty
  · obtain ⟨u,yes⟩ := ne
    obtain ⟨bad,eq⟩ := mem_filter.mp yes
    obtain ⟨ok,no⟩ := (mem_outliers run).mp bad
    obtain ⟨G,g,high⟩ := witness ok no
    rw [eq] at g
    refine le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) high)
      (card_le_card ?_)) (chain_bound sym A g)
    intro v mem
    obtain ⟨old,same⟩ := mem_filter.mp mem
    exact mem_chains.mpr ⟨same,descends_of_valid hh ((mem_outliers run).mp old).1
      (by rwa [same])⟩
  simp only [not_nonempty_iff_eq_empty.mp ne,card_empty,mul_zero,Nat.zero_le]

theorem tail (sym : symmetric F) (run : Replay.RealLog q hh k t)
    (r R : Nat) (i : Slot q) :
    2^(R+1) * (outliers hh F r k R i t).card ≤ Fintype.card α := by
  rw [card_eq_sum_card_fiberwise (f := fun u ↦ (F u).1) (t := univ) (fun _ _ ↦ mem_univ _),
    mul_sum]
  refine le_trans (sum_le_sum (fun A _ ↦ group_outliers sym run A r R i)) ?_
  simp only [grouped,sum_card_fiberwise_eq_card_filter,mem_univ,filter_true,card_univ,le_rfl]

theorem split_count (hh : 0 < h) (F : α → Seed m q h) (r k R : Nat)
    (i : Slot q) (t : Transcript (User m)) :
    (goodSet hh F r k R i t).card + (outliers hh F r k R i t).card =
      (LayerCuts.sampleSet F k i t).card := by
  classical
  exact card_filter_add_card_filter_not _

theorem preserve (sym : symmetric F) (run : Replay.RealLog q hh k t)
    (hit : Dense F B k 0 i t) (pay : B ≤ 2^R) (r : Nat) :
    Fintype.card α ≤ (2*B) * (goodSet hh F r k R i t).card := by
  have lower : Fintype.card α ≤ B * (LayerCuts.sampleSet F k i t).card := hit
  rw [← split_count hh F r k R,mul_add] at lower
  have upper := tail sym run r R i
  have low : 2*B * (outliers hh F r k R i t).card ≤ Fintype.card α :=
    le_trans (Nat.mul_le_mul_right _ ((Nat.mul_le_mul_left 2 pay).trans_eq
      (pow_succ' 2 R).symm)) upper
  rw [mul_assoc] at low ⊢
  omega

theorem narrow_of_sym [Nonempty α] (sym : symmetric F) (run : Replay.RealLog q hh k t)
    (hit : Dense F B k 0 i t) (pay : B ≤ 2^R) (r : Nat) :
    narrow hh r (2*B) k R i t :=
  ⟨α,inferInstance,inferInstance,F,sym,preserve sym run hit pay r⟩

theorem flat_orbit [Nonempty α] (sym : symmetric F) (run : Replay.RealLog q hh k t)
    (hit : Dense F B k 0 i t) (pay : B ≤ 2^R) :
    possible h (q+2) ((h+1)^2*(2*B)) k R i t := by
  have payFlat := ((narrow_of_sym sym run hit pay 0).localCrop run).possible run
  simpa only [zero_add,pow_one] using payFlat

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
