module

public import Proofs.BeeKEM.PPT.Frontier.PolarTuples
public import Proofs.BeeKEM.PPT.Frontier.PolarSorted
public import Proofs.BeeKEM.PPT.Frontier.PolarCancel

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Live.Wide.Select.Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open Layers (Seat Card card cardEncoding Cell cellEnc)
open Phase.Private (flexPlayer totalFlex)
open Phase.Private.Window

namespace Polar

namespace Tuples

open Finset

theorem image_delta {d : Nat} (g : Fin d → Nat) (inj : Function.Injective g)
    (f : Finset Nat → ℝ) :
    (∑ t ∈ (univ : Finset (Fin d)).powerset, (-1 : ℝ) ^ (d - t.card) * f (t.image g)) =
      delta f (univ.image g) := by
  rw [delta,powerset_image,sum_image (image_injective inj).injOn]
  simp only [card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem small_choice (Q d j : Nat) (B : Finset (Fin d)) :
    (select Q d j B).card ≤ d := by
  unfold select
  split
  · exact card_image_le.trans (card_finset_fin_le B)
  exact Nat.zero_le _

theorem subset_choice (Q d j : Nat) (B : Finset (Fin d)) :
    select Q d j B ⊆ select Q d j univ := by
  unfold select
  split
  · exact Finset.image_mono (digits Q d j) (subset_univ _)
  exact Subset.rfl

theorem group (Q d j : Nat) (f : Finset Nat → Finset Nat → ℝ)
    (zero : d = 0 → j < (Q+1)^d) :
    (∑ t ∈ (univ : Finset (Fin d)).powerset, (-1 : ℝ) ^ (d - t.card) *
      f (select Q d j univ) (select Q d j t)) =
    if j < (Q+1)^d ∧ StrictMono (digits Q d j) then
      delta (f (univ.image (digits Q d j))) (univ.image (digits Q d j)) else 0 := by
  unfold select
  split
  · rename_i ok
    exact image_delta _ ok.2.injective _
  rename_i bad
  have hd : 0 < d := by
    by_contra! none
    have eq := Nat.eq_zero_of_le_zero none
    have lt := zero eq
    subst d
    exact bad ⟨lt,fun {x} ↦ Fin.elim0 x⟩
  have nonempty : (univ : Finset (Fin d)).Nonempty :=
    ⟨⟨0,hd⟩,mem_univ _⟩
  have stop := cancel _ nonempty
  rw [card_univ,Fintype.card_fin] at stop
  rw [← sum_mul,stop,zero_mul]

end Tuples

end Polar

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
