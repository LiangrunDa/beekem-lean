module

public import Proofs.BeeKEM.Security.SelectLevelsLeafProofReason

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick ViewBound scanBound scan_poly)
open Neighborhood (Coord value)
open TracePlan (required Contains)
open BoundedProfile (restrict without)
open AncestorCheck (Token Candidate clash linked age)
open Levels.Retention (level)

variable {t : Transcript (User m)} {i j : Slot q} {c : Coord m q}
    {hh : 0 < h} {k d r l v : Nat} {M N : Profile m q} {B : Profile m q}
    {a : Address m q h} {x : User m} {s : View} {u : Option (Slot q)}

open TracePlan (expiry expiry_witness)
open AncestorCheck (searchFee search_poly)

def clear (M : Profile m q) (t : Transcript (User m)) (w : Nat) : Tick Bool :=
  let res := WalletGap.search M w t
  ⟨res.value.isNone,res.steps+2⟩

theorem clear_iff {w : Nat} :
    (clear M t w).value = true ↔ M.leaves.OutsideWallet t.log w := by
  simp only [clear,Option.isNone_iff_eq_none,WalletGap.none_iff]

def lastWindow (M : Profile m q) (t : Transcript (User m)) := Grow.best (clear M t) (q+1)

theorem last_eq (len : t.log.length ≤ q+1) (eq : expiry M.leaves t = (r : WithTop Nat)) :
    (lastWindow M t).value = r := by
  have zero : (clear M t 0).value = true := clear_iff.mpr (Profile.outside_zero M t)
  obtain ⟨_,on,high⟩ := Grow.best_spec _ zero (q+1)
  have yes := TracePlan.outside_iff.mp (clear_iff.mp on)
  rw [eq] at yes
  obtain ⟨le,ok,_⟩ := expiry_witness eq
  exact le_antisymm (WithTop.coe_le_coe.mp yes) (high r (le.trans len) (clear_iff.mpr ok))

theorem last_spec (len : t.log.length ≤ q+1) (bad : ¬ M.leaves.OutsideWallet t.log k) :
    let w := (lastWindow M t).value
    w < k ∧ expiry M.leaves t = (w : WithTop Nat) ∧
      M.leaves.OutsideWallet t.log w ∧ ¬ M.leaves.OutsideWallet t.log (w+1) := by
  have lt := lt_of_not_ge (mt TracePlan.outside_iff.mpr bad)
  dsimp only
  cases eq : expiry M.leaves t with
  | top => exact ((eq ▸ lt : (⊤ : WithTop Nat) < ↑k).not_ge le_top).elim
  | coe r =>
    rw [eq] at lt
    rw [last_eq len eq]
    refine ⟨WithTop.coe_lt_coe.mp lt,rfl,(expiry_witness eq).2.1,?_⟩
    rw [TracePlan.outside_iff,eq]
    exact fun le ↦ (Nat.not_succ_le_self r) (WithTop.coe_le_coe.mp le)

def lastFee (q : Nat) := 1 + (q+1)*(searchFee q (q+1) + 2 + 4)

theorem last_steps (M : Profile m q) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (lastWindow M t).steps ≤ lastFee q :=
  Grow.best_steps (fun w ↦ Nat.add_le_add_right (WalletGap.search_steps M w len views) 2) _

theorem last_poly {q : Nat → Nat} (pq : PolyBound q) : PolyBound (fun z ↦ lastFee (q z)) :=
  let one := PolyBound.const 1
  let len := pq.add one
  one.add (len.mul (((search_poly pq len).add (PolyBound.const 2)).add (PolyBound.const 4)))

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LeafProof
