module

public import Proofs.BeeKEM.Security.PhasePrivateWindowBandsMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Private.Window

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Meter (Actor)
open Oracle
open Learning Learning.BatchFit Learning.BatchFit.Prune
open Sampling (Setup)
open Learning.BatchFit.Prune.Filtered.VCD.Input
open Learning.BatchFit.Prune.Filtered.VCD.Input.Training.Meter
  (seeds steps plainTrace derivedTrace mode)

variable {P : Nat → Suite} {bits m q h r s L W N : Nat → Nat} {σ : Nat → Type}
open Pack (Feature Online)
open Cost (Tick)
open Lottery.Retry (mean mean_const)
open Residual (Amount magnitude)
open RandomBits (clipped)

namespace Extra

variable (r s : Nat → Nat)

def width : Nat → Nat := fun z ↦ r z + s z

theorem poly (pr : PolyBound r) (ps : PolyBound s) : PolyBound (width r s) := pr.add ps

def join (z : Nat) :
    Fin (count r z) × Fin (count s z) ≃ Fin (count (width r s) z) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 (r z) (s z)).symm)

def unpack (z j : Nat) : Fin (count r z) × Fin (count s z) :=
  (join r s z).symm ⟨j % count (width r s) z, Nat.mod_lt j (positive _ _)⟩

theorem unpack_join (z : Nat) (i : Fin (count r z)) (v : Fin (count s z)) :
    unpack r s z (join r s z (i,v)).val = (i,v) := by
  simp only [unpack, Nat.mod_eq_of_lt (join r s z (i,v)).isLt,Fin.eta,Equiv.symm_apply_apply]

theorem split (z : Nat) (g : Fin (count (width r s) z) → ℝ) :
    mean g =
      mean fun i : Fin (count r z) ↦ mean fun v : Fin (count s z) ↦ g (join r s z (i,v)) := by
  rw [mean, ← Equiv.sum_comp (join r s z) g, Fintype.sum_prod_type]
  have card : count (width r s) z = count r z * count s z := pow_add _ _ _
  simp only [mean, ← Finset.sum_div, div_div, card, Nat.cast_mul, mul_comm]

variable {r} {X : Nat → Type}

def expand (A : DrawCode r X) : DrawCode (width r s) X :=
  fun z j ↦
    let u := A z (unpack r s z j.val).1
    ⟨u.value, u.steps + (r z + s z + 5)⟩

theorem expand_fix (A : DrawCode r X) (z : Nat) (i : Fin (count r z)) (v : Fin (count s z)) :
    fix (expand s A) (join r s z (i,v)).val z = fix A i.val z := by
  rw [fix_eq,fix_eq]
  simp only [expand, unpack_join]

theorem expand_fast {A : DrawCode r X} (pr : PolyBound r) (ps : PolyBound s)
    (ready : Private.Fast A) : Private.Fast (expand s A) := by
  obtain ⟨u,pu,l⟩ := ready
  exact ⟨_,pu.add ((pr.add ps).add (PolyBound.const 5)),fun z _ ↦ Nat.add_le_add_right (l z _) _⟩

variable (A : Original P bits m σ r) (T : Tagged P bits m q σ r)

theorem raw_fast (pr : PolyBound r) (ps : PolyBound s) (active : RawFast q A) :
    RawFast q (expand s A) := by
  obtain ⟨v,pv,l⟩ := active.2
  exact ⟨expand_fast s pr ps active.1,v,pv,fun z _ ↦ l z _⟩

theorem flex_fast (pr : PolyBound r) (ps : PolyBound s) (active : FlexFast T) :
    FlexFast (expand s T) := by
  obtain ⟨v,pv,l⟩ := active.2
  exact ⟨expand_fast s pr ps active.1,v,pv,fun z _ ↦ l z _⟩

theorem raw_play (q : Nat → Nat) (z : Nat) (i : Fin (count r z)) (v : Fin (count s z)) :
    rawPlayer q (expand s A) (join r s z (i,v)).val z = rawPlayer q A i.val z := by
  simp only [rawPlayer,Actor.originals,expand_fix]

theorem flex_play (z : Nat) (i : Fin (count r z)) (v : Fin (count s z)) :
    flexPlayer (expand s T) (join r s z (i,v)).val z = flexPlayer T i.val z := by
  simp only [flexPlayer,Actor.tagged,expand_fix]

end Extra

end Proofs.BeeKEM.Security.Live.Phase.Private.Window
