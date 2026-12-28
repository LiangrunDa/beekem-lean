module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesFlat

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

theorem possible.mono {R' W' B' : Nat} (ok : possible h W B k R i t)
    (size : W ≤ W') (pay : B ≤ B') (radius : R ≤ R') :
    possible h W' B' k R' i t := by
  obtain ⟨c,low,hit⟩ := ok
  refine ⟨c,low.trans size,le_trans hit (Nat.mul_le_mul pay (card_le_card ?_))⟩
  intro u mem
  obtain ⟨M,good,le⟩ := (mem_hits (F := orbit c) (u := u)).mp mem
  exact mem_hits.mpr ⟨M,good,le.trans radius⟩

theorem possible.checked (run : Replay.RealLog q hh k t) (screen : Screen.Accept k i.val t)
    (ok : possible h W B k R i t) : TracePlan.CheckedOld hh k i t := by
  obtain ⟨c,_,hit⟩ := ok
  have le : Fintype.card (Histograms.Group m q) ≤ B * (hits (orbit c) k R i t).card := hit
  obtain ⟨u,yes⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le le))
  obtain ⟨M,good,_⟩ := mem_hits.mp yes
  exact (run.checked screen).mp (TracePlan.full_of_valid good.1 good.2.1.ge)

theorem full_crop (c : Seed m q h) : crop 0 (Fin.last h) c = c := by
  refine Prod.ext rfl (funext fun j ↦ Fin.ext ?_)
  rw [crop_val,Fin.val_zero,Fin.val_last,Nat.zero_max,min_eq_right]
  exact Nat.le_of_lt_succ (c.2 j).isLt

theorem possible.localCrop (run : Replay.RealLog q hh k t) (ok : possible h W B k 0 i t) :
    Volumes.localCrop hh W B k R i t := by
  obtain ⟨c,low,hit⟩ := ok
  refine ⟨_,inferInstance,inferInstance,orbit c,Histograms.orbit_symmetric c,
    le_trans hit (Nat.mul_le_mul_left _ (card_le_card ?_))⟩
  intro u mem
  have valid := (LayerCuts.accepted_iff (F := orbit c) (u := u) run).mp mem
  have ord : (0 : Fin (h+1)) ≤ Fin.last h := Nat.zero_le _
  refine mem_useful.mpr ⟨valid,0,Fin.last h,ord,?_,(crop_iff run valid ord).mp ?_⟩
  · rwa [full_crop,orbit,volume_act]
  rw [full_crop]
  obtain ⟨M,good,few⟩ := (Density.serves_zero run).mpr valid
  exact ⟨M,good,few.trans (Nat.zero_le _)⟩

theorem flat_support [Nonempty α] (sym : symmetric F) (run : Replay.RealLog q hh k t)
    (hit : Dense F B k 0 i t) (pay : B ≤ 2^R) :
    ∃ c : Seed m q h, (∀ j, c.2 j = c.2 0) ∧
      Dense (orbit c) ((h+1)^2*(2*B)) k R i t := by
  obtain ⟨c,low,yes⟩ := flat_orbit sym run hit pay
  exact ⟨c,flat_of_le low,yes⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
