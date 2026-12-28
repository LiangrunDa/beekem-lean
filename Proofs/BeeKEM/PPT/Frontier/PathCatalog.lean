module

public import Proofs.BeeKEM.PPT.Frontier.PathRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Levels
open Levels.Family
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret SingleChallenge Batch.Path Agreement
open Phase.Private Phase.Private.Window
open VisibleRoute
open Select.Meter (Actor)
open Lottery.Retry (mean)
open Oracle.RandomBits (clipped clipped_pos)
open HistoryClient

namespace Paths

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {T : Tagged P bits m q σ r}
    {D : Phase.Private.Original P bits m σ r} {z : Nat}

open Training

variable {flex : Bool} {X Y : Players P bits m q r}

private theorem leaves_eq {M Q : Nat} {F G : Profile M Q}
    (eq : TracePlan.chosen F = TracePlan.chosen G) : F.leaves = G.leaves := by
  have coord (c : Neighborhood.Coord M Q) :
      Neighborhood.value F.leaves c = Neighborhood.value G.leaves c := by
    apply Bool.eq_iff_iff.mpr
    rw [← TracePlan.mem_chosen,← TracePlan.mem_chosen,eq]
  exact congrArg₂ Mask.mk (funext fun b ↦ coord (.inl b)) (funext fun j ↦ coord (.inr j))

theorem Catalog.packed (ok : Catalog S flex Y) (live : Bounded Y) : Packed S flex Y := by
  classical
  obtain ⟨d,ev⟩ := ok
  refine ⟨d,?_⟩
  filter_upwards [ev] with z get
  intro k lo hi a i bit U good apart
  obtain ⟨R,small,rule⟩ := get k lo hi i
  let key := fun j ↦ TracePlan.chosen (TracePlan.required (Varying.positive q z) i
    (Training.actual S flex Y z k a i bit j))
  have sub : U.image key ⊆ R := Finset.image_subset_iff.mpr fun j hj ↦
    (rule a i bit j (good j hj).1).1
  have inj : Set.InjOn key ↑U := by
    intro x hx y hy eq
    by_contra ne
    have gx := good x hx
    have gy := good y hy
    exact apart x hx y hy ne (choose_covers (real_log live) gx.1 (gx.2 i gx.1)
      (real_log live) gy.1 (.inr (leaves_eq eq)))
  rw [← Finset.card_image_iff.mpr inj]
  exact (Finset.card_le_card sub).trans small

theorem Catalog.filled (ok : Catalog S flex Y) : Filled S flex Y := by
  obtain ⟨_,ev⟩ := ok
  filter_upwards [ev] with z get
  intro k lo hi a u bit j t _ i hit
  obtain ⟨_,_,rule⟩ := get k lo hi i
  exact (rule a u bit j hit).2

end Paths

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
