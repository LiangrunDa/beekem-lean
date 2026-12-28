module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (c : Nat) (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

variable (A : Veil.Player U P n) {b r : Nat}

theorem fit_iff (le : b ≤ r) :
    (trace c D f k ω w (player fill c k r A)).toFinset.card ≤ b ↔
      (trace c D f k ω w A).toFinset.card ≤ b := by
  have E := congrArg List.length (agree fill c D f k ω w A r (b+1) (Nat.succ_le_succ le))
  rw [List.length_take,List.length_take,FirstKey.card_order,FirstKey.card_order] at E
  omega

theorem stable (le : b ≤ r)
    (room : (trace c D f k ω w (player fill c k r A)).toFinset.card ≤ b) :
    (D.derived f).game.run (player fill c k b A) k w ω = (D.derived f).game.run A k w ω ∧
    journal (D.derived f).game k ω w (player fill c k b A) = journal (D.derived f).game k ω w A :=
  saturated fill c D f k ω w A ((fit_iff fill c D f k ω w A le).mp room)

theorem pair_eq (le : b ≤ r)
    (room : (trace c D f k ω w A).toFinset.card ≤ b) :
    (D.derived f).game.run (player fill c k r A) k w ω =
      (D.derived f).game.run (player fill c k b A) k w ω :=
  (saturated fill c D f k ω w A (room.trans le)).1.trans (saturated fill c D f k ω w A room).1.symm

theorem common_key (le : b ≤ r) :
    (trace c D f k ω w (player fill c k r A)).eraseDups[b]? =
      (trace c D f k ω w A).eraseDups[b]? := by
  have E := congrArg (fun l : List P.PK ↦ l[b]?)
    (agree fill c D f k ω w A r (b+1) (Nat.succ_le_succ le))
  simpa only [List.getElem?_take,Nat.lt_succ_self,ite_true] using E

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
