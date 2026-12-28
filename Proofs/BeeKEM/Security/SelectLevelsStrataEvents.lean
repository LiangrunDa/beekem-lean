module

public import Proofs.BeeKEM.Security.SelectLevelsStrataPaid

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)

variable {P : Nat → Suite} {bits m q h L : Nat → Nat} {σ : Nat → Type}

open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Varying (height poly_height)

def strataRef (m : Nat → Nat) (pq : PolyBound q) : References m q :=
  ⟨fun z ↦ 4+(height q z+1),(PolyBound.const 4).add ((poly_height pq).add (PolyBound.const 1)),
    fun z _ ↦ Strata.catalog (m z) (q z) (Varying.positive q z)⟩

def overCost (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Strata.Excess (Varying.positive q z) k (R z) (d z).2.2.1

def strataGap (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦ overdue d z k t ∨ overCost R d z k t

def canPay (R : Nat → Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k t ↦
    let i := (d z).2.2.1
    let hh := Varying.positive q z
    Screen.Accept k i.val t → ¬ (Profile.entire (m z) (q z)).OutsideWallet t.log k →
      TracePlan.CheckedOld hh k i t → Strata.Affordable hh k (R z) i t

def stableCut (r b : Nat) (d : Target.Selectors m q) : PublicEvent m :=
  fun z k ↦ Strata.Stable (height q z) k r b (d z).2.2.1

variable (pq : PolyBound q) (R : Nat → Nat) (d : Target.Selectors m q)

theorem strata_same :
    RealIff q ((strataRef m pq).pending (.full R) d) (strataGap R d) := by
  intro z k pos _ t run
  exact (Strata.pending_iff run).trans
    (or_congr (denied_overdue d z k pos t run.log) Iff.rfl)

theorem strata_between :
    BetweenEvents q (overdue d) ((strataRef m pq).pending (.full R) d) (overCost R d) :=
  fun z k pos le t run ↦
    let same := strata_same pq R d z k pos le t run
    ⟨fun bad ↦ same.mpr (.inl bad),same.mp⟩

theorem cost_sub : RealSub q (overCost R d) (exceptFor (canPay R d)) :=
  fun _ _ pos _ _ run bad paid ↦
    Strata.no_excess run pos (paid bad.1 bad.2.1 bad.2.2.1) bad

theorem cut_sub (r b : Nat) :
    RealSub q ((strataRef m pq).pending (.full (fun _ ↦ b+(2^r-1)+1)) d)
      (exceptFor (stableCut r b d)) :=
  fun _ _ pos _ _ run bad ok ↦ Strata.no_pending run pos ok bad

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family
