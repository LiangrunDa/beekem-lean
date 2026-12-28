module

public import Proofs.BeeKEM.Security.SelectLevelsSharedAlign

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset TracePlan
open Names (Region Real)
open Neighborhood (Coord value)
open Exposure (revealed)
open Replay.Mixed (Seed encode)

variable {i j : Slot q} {hh : 0 < h} {k l : Nat} {p s : Region m}
    {t r : Transcript (User m)} {M N : Profile m q} {x : Coord m q}

noncomputable def seed (hh : 0 < h) (i : Slot q) (p : Region m) : Seed m q h :=
  ((join hh i p).initial,fun j ↦ ⟨(join hh i p).keep j,Nat.lt_succ_of_le (cap ..)⟩)

theorem encode_seed (real : Real hh i p) (mem : p k t) :
    encode i (seed hh i p) = join hh i p := by
  suffices row : ∀ j, (encode i (seed hh i p)).keep j = (join hh i p).keep j from
    Contains.eq ⟨fun _ on ↦ on,fun j ↦ (row j).ge⟩ ⟨fun _ on ↦ on,fun j ↦ (row j).le⟩
  intro j
  simp only [encode,seed]
  split
  · rename_i eq
    subst j
    exact le_antisymm ((required_deep hh i t).symm.le.trans ((le mem).2 i)) (cap ..)
  split
  · rfl
  rename_i ne later
  by_contra nz
  obtain ⟨l,r,hr,on⟩ := keep_iff.mp (Nat.pos_of_ne_zero (Ne.symm nz))
  obtain ⟨run,hit⟩ := real l r hr
  have before := Cone.le_event (Cone.required_mem run hit.2.2 on)
  exact ne (le_antisymm (show j ≤ i from Nat.le_of_succ_le_succ before) (le_of_not_gt later))

theorem access {c : Seed m q h}
    (good : (Evidence.byLog q h k t).Valid (encode i c)) :
    chosen (required hh i t) ⊆ chosen (encode i c) ∧
      Disjoint (chosen (encode i c)) (revealed q k t) :=
  ⟨chosen_sub (TracePlan.least_required hh good (Replay.Mixed.deep i c).ge),
    free_iff.mp (TracePlan.valid_iff.mp good).2⟩

theorem necessary (hh : 0 < h) (joint : Names.Joint h i p) : Safe hh i p := by
  obtain ⟨_,yes⟩ := joint
  exact fun k t ht l r hr ↦ Disjoint.mono_left (access (hh := hh) (yes k t ht)).1
    (access (hh := hh) (yes l r hr)).2

theorem handles (real : Real hh i p) (ok : Aligned hh i p) (safe : Safe hh i p)
    (mem : p k t) :
    (Evidence.byLog q h k t).Valid (encode i (seed hh i p)) := by
  rw [encode_seed real mem]
  exact join_valid real ok safe mem

theorem joint_iff (real : Real hh i p) (ok : Aligned hh i p) : Names.Joint h i p ↔ Safe hh i p :=
  ⟨necessary hh,fun safe ↦ ⟨_,fun _ _ mem ↦ handles real ok safe mem⟩⟩

theorem least_seed {c : Seed m q h} (real : Real hh i p) (mem : p k t)
    (fits : ∀ l r, p l r → (Evidence.byLog q h l r).Valid (encode i c)) :
    Contains (encode i c) (encode i (seed hh i p)) := by
  rw [encode_seed real mem]
  exact least fun l r hr ↦ TracePlan.least_required hh (fits l r hr) (Replay.Mixed.deep ..).ge

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows
