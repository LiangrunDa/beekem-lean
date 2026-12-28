module

public import Proofs.BeeKEM.Security.SelectLevelsVolumesSize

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

variable {α : Type} [Fintype α] {F : α → Seed m q h} {u : α}

noncomputable def hits (F : α → Seed m q h) (k R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Density.accepted F (Density.index (Evidence.byLog q h k t) i (touched i t.log) R)

noncomputable def cheap (F : α → Seed m q h) (W k R : Nat) (i : Slot q)
    (t : Transcript (User m)) :=
  (hits F k R i t).filter fun u ↦ volume (F u) ≤ W

theorem mem_hits : u ∈ hits F k R i t ↔ Serves k R i (F u) t :=
  Density.mem_accepted.trans Density.accept_iff

theorem mem_cheap : u ∈ cheap F W k R i t ↔ Serves k R i (F u) t ∧ volume (F u) ≤ W :=
  mem_filter.trans (and_congr_left' mem_hits)

def many (F : α → Seed m q h) (W B k R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  Fintype.card α ≤ B * (cheap F W k R i t).card

def possible (h W B k R : Nat) (i : Slot q) (t : Transcript (User m)) :=
  ∃ c : Seed m q h, volume c ≤ W ∧ Dense (orbit c) B k R i t

theorem many.dense (ok : many F W B k R i t) : Dense F B k R i t :=
  le_trans ok (Nat.mul_le_mul_left _ (card_le_card (filter_subset _ _)))

theorem many_of_dense (bound : ∀ u, volume (F u) ≤ W)
    (ok : Dense F B k R i t) : many F W B k R i t :=
  le_trans ok (Nat.mul_le_mul_left _ (card_le_card
    fun u mem ↦ mem_filter.mpr ⟨mem,bound u⟩))

theorem to_orbit [Nonempty α] (sym : symmetric F) (ok : many F W B k R i t) :
    possible h W B k R i t := by
  let A (u : α) := cheap (orbit (F u)) W k R i t
  let C (g : Histograms.Group m q) := cheap (act g ∘ F) W k R i t
  have all (g : Histograms.Group m q) : Fintype.card α ≤ B * (C g).card := by
    obtain ⟨f,inj,eq⟩ := sym g⁻¹
    refine le_trans ok (Nat.mul_le_mul_left _ (card_le_card_of_injOn f ?_ inj.injOn))
    intro u yes
    apply mem_cheap.mpr
    simp only [Function.comp_apply,eq,Histograms.act_mul,inv_mul_cancel,Histograms.act_one]
    exact mem_cheap.mp yes
  obtain ⟨u,low⟩ := Histograms.some_row A C (fun _ _ ↦
    by simp only [C,A,mem_cheap,Function.comp_apply,orbit]) all
  obtain ⟨g,yes⟩ := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le low))
  have le := (mem_cheap.mp yes).2
  rw [orbit,volume_act] at le
  exact ⟨F u,le,many.dense low⟩

theorem possible_iff :
    possible h W B k R i t ↔
    ∃ (β : Type) (_ : Fintype β) (_ : Nonempty β) (G : β → Seed m q h),
      symmetric G ∧ many G W B k R i t := by
  constructor
  · rintro ⟨c,le,ok⟩
    refine ⟨_,inferInstance,inferInstance,orbit c,Histograms.orbit_symmetric c,
      many_of_dense ?_ ok⟩
    intro u
    rwa [orbit,volume_act]
  rintro ⟨β,inst,ne,G,sym,ok⟩
  exact to_orbit sym ok

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Volumes
