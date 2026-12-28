module

public import Proofs.BeeKEM.Security.SelectLevelsIntervalCount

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
variable {T : Finset (Coord m q)} {α : Type} [Fintype α]
variable {B : Nat} {F : α → Seed m q h}

def Paid (F : α → Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) (B : Nat) :=
  Fintype.card α ^ T.card ≤ B * ∏ a ∈ T, (hits F M N a).card

theorem serves {u : Coord m q → α} (good : Good E i M) (J : Finset (Coord m q))
    (small : (J \ T).card ≤ R) (fit : u ∈ draws F M (roof E M) T) :
    CloseTo E i J R (sample F u) := by
  refine RowBox.close_iff.mpr ⟨M,good,(card_le_card ?_).trans small⟩
  intro a mem
  obtain ⟨yes,bad⟩ := mem_filter.mp mem
  refine mem_sdiff.mpr ⟨yes,fun inside ↦ ?_⟩
  have reach := mem_draws.mp fit a inside
  exact bad.elim reach.1.not_gt reach.2.not_gt

theorem dense [Nonempty α] (good : Good (Evidence.byLog q h k t) i M)
    (small : (touched i t.log \ T).card ≤ R)
    (cheap : Paid F M (roof (Evidence.byLog q h k t) M) T B) :
    Dense (sample F) B k R i t := by
  apply (density_iff.mpr cheap).trans
  apply Nat.mul_le_mul_left
  exact card_le_card fun _ mem ↦ Density.mem_accepted.mpr (Density.accept_iff.mpr
    (serves good _ small mem))

variable {β : Type} [Fintype β]

def mix (f : β → α → Seed m q h) (u : β × α) := f u.1 u.2

theorem mix_dense {f : β → α → Seed m q h} {y : β}
    (yes : Dense (f y) B k R i t) : Dense (mix f) (Fintype.card β * B) k R i t := by
  unfold Density.Dense at *
  rw [Fintype.card_prod,mul_assoc]
  apply Nat.mul_le_mul_left
  refine yes.trans (Nat.mul_le_mul_left _ ?_)
  exact card_le_card_of_injOn (Prod.mk y)
    (fun u mem ↦ Density.mem_accepted.mpr
      ((Density.mem_accepted (p := f y) (y := u)).mp mem))
    (fun _ _ _ _ eq ↦ congrArg Prod.snd eq)

theorem directory [Nonempty α] (F : α → Seed m q h) (B : Nat) (pos : 0 < B) :
    ∃ D : Fin (B * Density.length m q h) → Seed m q h, ∀ k R i t M T,
      Good (Evidence.byLog q h k t) i M → (touched i t.log \ T).card ≤ R →
      Paid F M (roof (Evidence.byLog q h k t) M) T B → Near D k R i t := by
  obtain ⟨v,all⟩ := Density.exists_directory (sample F) B pos
  exact ⟨_,fun k R i t _ _ good small cheap ↦ all k R i t (dense good small cheap)⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
