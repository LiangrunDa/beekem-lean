module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesOrbit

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

abbrev Label (m q h W : Nat) :=
  (Bool → Fin (m+2)) × {f : Fin (h+1) → Fin (q+2) // units f ≤ W}

abbrev Space (m q h W : Nat) := Option (Label m q h W) × Histograms.Group m q

def rate (m h W : Nat) := (m+2)^2 * (2^(h+1) * W^2) + 1

theorem labels (m q h W : Nat) :
    Fintype.card (Option (Label m q h W)) ≤ rate m h W := by
  unfold Label rate
  rw [Fintype.card_option,Fintype.card_prod,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
  have le := count (Fin (h+1)) (q+2) W
  rw [Fintype.card_fin] at le
  exact Nat.succ_le_succ (Nat.mul_le_mul_left _ le)

noncomputable def seed (l : Option (Label m q h W)) : Seed m q h :=
  match l with
  | none => default
  | some v => representative (v.1,v.2.val)

noncomputable def pool (m q h W : Nat) : Space m q h W → Seed m q h :=
  Intervals.mix fun l ↦ orbit (seed l)

theorem pool_symmetric (m q h W : Nat) : symmetric (pool m q h W) := by
  intro g
  exact ⟨fun u ↦ (u.1,u.2*g),fun _ _ eq ↦ Prod.ext (Prod.mk.inj eq).1
    (mul_right_cancel (Prod.mk.inj eq).2),fun _ ↦ rfl⟩

theorem pool_le (u : Space m q h W) : volume (pool m q h W u) ≤ max (q+2) W := by
  rw [pool,Intervals.mix,orbit,volume_act]
  cases u.1 with
  | none => exact (default_le ..).trans (le_max_left _ _)
  | some v => exact (rep_le (v.1,v.2.val)).trans (max_le_max_left _ v.2.property)

theorem dense (ok : possible h W B k R i t) :
    Dense (pool m q h W) (rate m h W * B) k R i t := by
  obtain ⟨c,low,yes⟩ := ok
  let l : Option (Label m q h W) := some ((shape c).1,⟨(shape c).2,low⟩)
  obtain ⟨g,eq⟩ : ∃ g, act g (seed l) = c := Histograms.recover c
  have one : Dense (orbit (seed l)) B k R i t := by
    refine le_trans yes (Nat.mul_le_mul_left _ (card_le_card_of_injOn (fun u ↦ g*u) ?_
      (fun _ _ _ _ e ↦ mul_left_cancel e)))
    intro u mem
    apply mem_hits.mpr
    rw [orbit,← Histograms.act_mul,eq]
    exact (mem_hits (F := orbit c) (u := u)).mp mem
  have all := Intervals.mix_dense (f := fun x ↦ orbit (seed x)) (y := l) one
  exact le_trans all (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (labels ..)))

theorem of_dense (ok : Dense (pool m q h W) B k R i t) :
    possible h (max (q+2) W) B k R i t :=
  to_orbit (pool_symmetric m q h W) (many_of_dense pool_le ok)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
