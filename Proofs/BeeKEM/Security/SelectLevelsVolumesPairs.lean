module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesGap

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

def fits (hh : 0 < h) (r k R : Nat) (i : Slot q) (t : Transcript (User m))
    (c : Seed m q h) :=
  ∃ A, permits (Evidence.byLog q h k t) c A ∧
    ∀ G, edges hh k i t A r G → (added i t c A).card + G.card ≤ R

theorem fits_iff (run : Replay.RealLog q hh k t) (ok : (D).Valid (P₀)) :
    fits hh r k R i t c ↔ ∃ l v : Fin (h+1), l ≤ v ∧ v.val ≤ l.val+r ∧
      Serves k R i (crop l v c) t := by
  constructor
  · rintro ⟨A,permit,small⟩
    obtain ⟨l,v,G,le,width,g,eq⟩ := optimum (hh := hh) ok permit r
    exact ⟨l,v,le,width,(crop_iff run ok le).mpr ⟨A,permit,eq.le.trans (small _ g)⟩⟩
  rintro ⟨l,v,le,width,served⟩
  obtain ⟨A,permit,low⟩ := (crop_iff run ok le).mp served
  exact ⟨A,permit,fun _ g ↦ (matching_le width g).trans low⟩

theorem fits.adjustable (ok : (D).Valid (P₀)) (pay : fits hh r k R i t c) :
    Volumes.adjustable hh ((q+2)^(r+1)) k R i t c := by
  obtain ⟨A,permit,small⟩ := pay
  obtain ⟨l,v,G,le,width,g,eq⟩ := optimum (hh := hh) ok permit r
  exact ⟨ok,l,v,le,(crop_small le c).trans (Nat.pow_le_pow_right (by omega) (by omega)),
    A,permit,eq.le.trans (small _ g)⟩

noncomputable def goodSet (hh : 0 < h) (F : α → Seed m q h) (r k R : Nat)
    (i : Slot q) (t : Transcript (User m)) : Finset α := by
  classical
  exact (LayerCuts.sampleSet F k i t).filter fun u ↦ fits hh r k R i t (F u)

def narrow (hh : 0 < h) (r B k R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (G : β → Seed m q h),
    symmetric G ∧ Fintype.card β ≤ B * (goodSet hh G r k R i t).card

theorem narrow.localCrop (run : Replay.RealLog q hh k t) (yes : narrow hh r B k R i t) :
    Volumes.localCrop hh ((q+2)^(r+1)) B k R i t := by
  classical
  obtain ⟨β,inst,ne,G,sym,hit⟩ := yes
  refine ⟨β,inst,ne,G,sym,le_trans hit (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro u mem
  obtain ⟨seen,low⟩ := mem_filter.mp mem
  exact mem_useful.mpr (fits.adjustable ((LayerCuts.accepted_iff run).mp seen) low)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
