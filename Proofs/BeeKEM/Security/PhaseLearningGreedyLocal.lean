module

public import Proofs.BeeKEM.Security.PhaseLearningGreedySupport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Lottery.Retry (mean mean_const hits misses failed)

open Pack (Feature Labeling Online throughRow)
open Pack.Keyed (Policy)
open HeldOut (Trace)
open Joint (Pair combine screen)

variable {P : Suite} {m q k B W n w t h : Nat}

variable {F : Feature m q W} {pool : Set (Trace m)}
    {v : Fin n → Trace m} {c : Fin n → Fin B}
    {Y : Fin (n+1) → Trace m} {i : Fin B}

def Local (F : Feature m q W) (k B : Nat) (pool : Set (Trace m)) : Prop :=
  ∀ n ≤ B*(q+2), ∀ Y : Fin (n+1) → Trace m, (∀ i, Y i ∈ pool) →
    ∀ c : Fin n → Fin B, Fits F k (Y ∘ Fin.succ) c → ∃ i, Fits F k Y (Fin.cons i c)

theorem extends_iff_local : Extends F k B pool ↔ Local F k B pool := by
  classical
  refine ⟨fun h n _ ↦ h n,?_⟩
  intro localFit n Y inside c old
  by_contra! miss
  choose s size _ fails using fun i ↦ obstruction old (miss i)
  let L := Finset.univ.biUnion s
  have small : L.card ≤ B*(q+2) := by
    calc
      L.card ≤ ∑ i, (s i).card := Finset.card_biUnion_le
      _ ≤ ∑ _ : Fin B, (q+2) := Finset.sum_le_sum fun i _ ↦ size i
      _ = B*(q+2) := by simp
  let f : Fin L.card → Fin n := fun x ↦ (L.equivFin.symm x).val
  have lists (i) (j) (hj : j ∈ s i) : ∃ a, f a = j := by
    let z : L := ⟨j,Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hj⟩⟩
    exact ⟨L.equivFin z,by simp [f,z]⟩
  let u : Fin (L.card+1) → Trace m := Fin.cons (Y 0) ((Y ∘ Fin.succ) ∘ f)
  have ok : ∀ a, u a ∈ pool := by
    intro a
    cases a using Fin.cases with
    | zero => exact inside 0
    | succ j => simpa only [u,Fin.cons_succ,Function.comp_apply] using inside (f j).succ
  have previous : u ∘ Fin.succ = (Y ∘ Fin.succ) ∘ f := by
    funext a
    exact Fin.cons_succ _ _ _
  obtain ⟨i,valid⟩ := localFit L.card small u ok (c ∘ f) (previous.symm ▸ old.sample f)
  apply fails i L.card u (c ∘ f) rfl _ valid
  intro j hj
  obtain ⟨a,rfl⟩ := lists i j hj
  exact ⟨a,Fin.cons_succ _ _ _,rfl⟩

theorem Local.trains (pos : 0 < B) (ok : Local F k B (allowed pool)) :
    Trains k (plan F pos) pool := (extends_iff_local.mpr ok).trains pos

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Greedy
