module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotLocal

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Personal

open LayerCuts (cut cuts mem_cuts)
variable {s H U V : Finset (User m)} {B C : Table m q} {w : Nat}

theorem bill_eq (H : Finset (User m)) (log : Timing.Actual t.dag t.log)
    (hit : Screen.Accept k i.val t) :
    bill H k i t * (works H k i t).card = Fintype.card (Perms m q) := by
  have eq : bill H k i t = ∏ x : User m, if x ∈ H then charge k i t x else 1 := by
    rw [← prod_filter,filter_mem_eq_inter,univ_inter,bill]
  rw [eq,works,Fintype.card_piFinset,←prod_mul_distrib,Fintype.card_fun]
  rw [← show (univ : Finset (User m)).card = Fintype.card (User m) from card_univ,← prod_const]
  refine prod_congr rfl fun x _ ↦ ?_
  by_cases mem : x ∈ H
  · rw [ite_eq_left mem,ite_eq_left mem]
    exact LayerCuts.cuts_count (separate log hit x)
  rw [ite_eq_right mem,ite_eq_right mem,one_mul,card_univ]

def ways (U V : Finset (User m)) := Separator.orders (U ∪ V) U

theorem ways_eq (free : Disjoint U V) :
    Separator.fee U V * (ways U V).card = Fintype.card (Separator.Order m) := by
  rw [ways,Separator.fee,←card_union_of_disjoint free]
  exact Separator.count subset_union_left

theorem prefixes {r : Separator.Order m} (free : Disjoint U V) (yes : r ∈ ways U V) :
    ∃ j : Fin (m+2), U ⊆ Separator.first r j.val ∧ Disjoint (Separator.first r j.val) V := by
  obtain ⟨j,eq⟩ := Separator.mem_orders.mp yes
  exact ⟨j,(Separator.of_inter free).mp eq⟩

end Personal

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
