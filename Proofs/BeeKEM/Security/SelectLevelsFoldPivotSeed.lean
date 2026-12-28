module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotPick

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

abbrev Seed (m q : Nat) := (Separator.Order m × Separator.Order m) × Perms m q

noncomputable def favorable (B C : Table m q) (s H : Finset (User m))
    (k : Nat) (i : Slot q) (t : Transcript (User m)) : Finset (Seed m q) :=
  (ways H (other s H k i t) ×ˢ ways (bad B s H k i t) (bad C s H k i t)) ×ˢ works H k i t

theorem count (log : Timing.Actual t.dag t.log) (hit : Screen.Accept k i.val t)
    (joint : Disjoint (bad B s H k i t) (bad C s H k i t)) :
    cost B C s H k i t * (favorable B C s H k i t).card = Fintype.card (Seed m q) := by
  rw [cost,favorable,card_product,card_product,Fintype.card_prod,Fintype.card_prod]
  rw [mul_mul_mul_comm,mul_mul_mul_comm (Separator.fee H _),
    ways_eq free,ways_eq joint,bill_eq H log hit]

def applySeed (B C : Table m q) (y : Seed m q) (a b : Fin (m+2)) : Table m q :=
  combine B C (Separator.first y.1.1 a.val) (Separator.first y.1.2 b.val) y.2

theorem applies {y : Seed m q} (joint : Disjoint (bad B s H k i t) (bad C s H k i t))
    (yes : y ∈ favorable B C s H k i t) :
    ∃ a b, defects (applySeed B C y a b) k i t ⊆ s := by
  obtain ⟨both,last⟩ := mem_product.mp yes
  obtain ⟨one,two⟩ := mem_product.mp both
  obtain ⟨a,ok⟩ := prefixes free one
  obtain ⟨b,valid⟩ := prefixes joint two
  exact ⟨a,b,correct ok valid last⟩

end Personal

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
