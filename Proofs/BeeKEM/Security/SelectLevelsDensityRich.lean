module

public import Proofs.BeeKEM.Security.SelectLevelsDensityPack

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Neighborhood (Coord)
open Replay.Mixed (Seed)
open Replay.Nearby (Near edits pending)
open Cover (touched)
open Levels.Retention (Good)
open RowBox (CloseTo changes)

variable {t : Transcript (User m)} {i j : Slot q} {x : User m} {a : Coord m q}
    {k R W d r b : Nat} {hh : 0 < h} {E : Evidence m q h}
    {M N V : Profile m q} {c : Seed m q h}
variable {T : Finset (Coord m q)} {α : Type} [Fintype α]

variable {p : Transcript (User m) → Prop} {B : Nat}

def Rich (hh : 0 < h) (k R B : Nat) (i : Slot q) (p : Transcript (User m) → Prop) : Prop :=
  ∃ n : Nat, 0 < n ∧ ∃ f : Fin n → Seed m q h, ∀ t, Needed hh k i p t → Dense f B k R i t

theorem dense_of_hit {F : Fin W → Seed m q h} (le : W ≤ B) (hit : Near F k R i t) :
    Dense F B k R i t := by
  obtain ⟨a,ok⟩ := (RowBox.near_iff F).mp hit
  have yes := accept_iff (t := t) (h := h) (i := i) (k := k) (R := R)
    (c := F a) (T := touched i t.log)
  unfold Dense
  rw [Fintype.card_fin]
  exact le.trans (Nat.le_mul_of_pos_right _ (card_pos.mpr
    ⟨a,mem_accepted.mpr (yes.mpr ok)⟩))

theorem Works.rich {F : Fin W → Seed m q h} (all : Works F hh k R i p) :
    Rich hh k R (W+1) i p := by
  let g : Fin (W+1) → Seed m q h := Fin.cases (Replay.Nearby.blank m q h) F
  refine ⟨_,Nat.succ_pos _,g,fun t need ↦ dense_of_hit le_rfl ?_⟩
  obtain ⟨a,ok⟩ := (RowBox.near_iff _).mp (all t need)
  exact (RowBox.near_iff g).mpr ⟨a.succ,by simpa [g] using ok⟩

theorem of_rich (pos : 0 < B) (rich : Rich hh k R B i p) :
    ∃ F : Fin (B * length m q h) → Seed m q h, Works F hh k R i p := by
  obtain ⟨n,hn,f,all⟩ := rich
  have : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  obtain ⟨v,ok⟩ := exists_directory f B pos
  exact ⟨_,fun t need ↦ ok _ _ _ _ (all t need)⟩

theorem rich_of_finite [Nonempty α] (f : α → Seed m q h)
    (many : ∀ t, Needed hh k i p t → Dense f B k R i t) : Rich hh k R B i p := by
  classical
  let e := (Fintype.equivFin α).symm
  refine ⟨Fintype.card α,Fintype.card_pos,f ∘ e,fun t need ↦ ?_⟩
  let D := index (Evidence.byLog q h k t) i (touched i t.log) R
  have le : (accepted f D).card ≤ (accepted (f ∘ e) D).card := by
    apply card_le_card_of_injOn e.symm _ e.symm.injective.injOn
    intro a ha
    rw [mem_coe,mem_accepted,Function.comp_apply,Equiv.apply_symm_apply]
    exact mem_accepted.mp ha
  unfold Dense
  rw [Fintype.card_fin]
  exact (many t need).trans (Nat.mul_le_mul_left _ le)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Density
