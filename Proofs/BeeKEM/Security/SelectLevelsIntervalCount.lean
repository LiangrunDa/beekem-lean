module

public import Proofs.BeeKEM.Security.SelectLevelsRegistrationPlayers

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

def sample (F : α → Seed m q h) (u : Coord m q → α) : Seed m q h :=
  (fun x ↦ (F (u (.inl x))).1 x,fun j ↦ (F (u (.inr j))).2 j)

omit [Fintype α] in
theorem want_sample (F : α → Seed m q h) (u : Coord m q → α) (a : Coord m q) :
    want (sample F u) a = want (F (u a)) a := by cases a <;> rfl

def hits (F : α → Seed m q h) (M N : Profile m q) (a : Coord m q) : Finset α :=
  univ.filter fun y ↦ level M a ≤ want (F y) a ∧ want (F y) a ≤ level N a

def draws (F : α → Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) :=
  Fintype.piFinset fun a ↦ if a ∈ T then hits F M N a else univ

theorem mem_draws {u : Coord m q → α} :
    u ∈ draws F M N T ↔
      ∀ a ∈ T, level M a ≤ want (sample F u) a ∧ want (sample F u) a ≤ level N a := by
  rw [draws,Fintype.mem_piFinset]
  apply forall_congr'
  intro a
  by_cases yes : a ∈ T <;> simp [yes,hits,want_sample]

theorem draws_card (F : α → Seed m q h) (M N : Profile m q) (T : Finset (Coord m q)) :
    (draws F M N T).card = (∏ a ∈ T, (hits F M N a).card) *
      (Fintype.card α)^(Fintype.card (Coord m q) - T.card) := by
  rw [draws,Fintype.card_piFinset,← prod_mul_prod_compl T]
  congr 1
  · exact prod_congr rfl fun a ha ↦ by rw [ite_eq_left ha]
  calc
    _ = ∏ _a ∈ Tᶜ, Fintype.card α :=
      prod_congr rfl fun a ha ↦ by rw [ite_eq_right (mem_compl.mp ha),card_univ]
    _ = _ := by rw [prod_const,card_compl]

theorem density_iff [Nonempty α] :
    Fintype.card (Coord m q → α) ≤ B * (draws F M N T).card ↔
      (Fintype.card α)^T.card ≤ B * (∏ a ∈ T, (hits F M N a).card) := by
  rw [Fintype.card_fun,draws_card,← mul_assoc]
  have eq : (Fintype.card α)^Fintype.card (Coord m q) =
      (Fintype.card α)^T.card * (Fintype.card α)^(Fintype.card (Coord m q) - T.card) := by
    rw [← pow_add,Nat.add_sub_of_le (card_le_univ T)]
  rw [eq]
  exact Nat.mul_le_mul_right_iff (by positivity)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Intervals
