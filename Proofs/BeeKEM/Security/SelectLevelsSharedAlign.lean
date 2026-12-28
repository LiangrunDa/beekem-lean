module

public import Proofs.BeeKEM.Security.SelectLevelsSharedJoin

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset TracePlan
open Names (Region Real Joint Directory)
open Neighborhood (Coord value)
open Exposure (revealed)
open Replay.Mixed (Seed encode)

variable {i j : Slot q} {hh : 0 < h} {k l : Nat} {p s : Region m}
    {t r : Transcript (User m)} {M N : Profile m q} {x : Coord m q}

def Aligned (hh : 0 < h) (i : Slot q) (p : Region m) :=
  ∀ k t, p k t → ∀ l r, p l r → ∀ j n,
    (required hh i t).keep j ≤ n+1 → n+1 < (required hh i r).keep j →
    ∀ xs, ((Evidence.byLog q h 0 t).inputs j)[n]? = some xs → ∀ g ∈ xs,
      ∃ ys, ((Evidence.byLog q h 0 r).inputs j)[n]? = some ys ∧ g ∈ ys

theorem Aligned.sub (ok : Aligned hh i p) (sub : ∀ k t, s k t → p k t) : Aligned hh i s :=
  fun k t ht l r hr ↦ ok k t (sub k t ht) l r (sub l r hr)

theorem real_sub (real : Real hh i p) (sub : ∀ k t, s k t → p k t) : Real hh i s :=
  fun k t ht ↦ real k t (sub k t ht)

theorem strong (mem : p k t) : Evidence.Stronger h (q+1) (join hh i p) (required hh i t) :=
  ⟨(le mem).1,fun a _ ↦ (min_le_left _ _).trans ((le mem).2 a)⟩

theorem join_zero (real : Real hh i p) (ok : Aligned hh i p) (mem : p k t) :
    (Evidence.byLog q h 0 t).Valid (join hh i p) := by
  obtain ⟨ini,row⟩ := (Evidence.wallet (z := HeaderLog.label (Evidence.separate m q h))).mp
    (Profile.outside_zero (join hh i p) t)
  refine ⟨ini,fun j ↦ ⟨row j,?_⟩⟩
  intro n xs get active g inside
  have byOne {l : Nat} {r : Transcript (User m)} (hr : p l r)
      (high : n+1 < (required hh i r).keep j) :
      (Evidence.byLog q h 0 r).Allows j (join hh i p) (n+2) := by
    obtain ⟨run,hit⟩ := real l r hr
    exact ((required_valid hh (run.ready hit)).2 j).mono high (strong hr) j.isLt.le
  by_cases low : n+1 < (required hh i t).keep j
  · exact (byOne mem low).2 n xs get (Nat.lt_succ_self _) _ inside
  obtain ⟨l,r,hr,high⟩ := keep_iff.mp active
  obtain ⟨ys,other,hg⟩ := ok k t mem l r hr j n (le_of_not_gt low) high xs get g inside
  exact (byOne hr high).2 n ys other (Nat.lt_succ_self _) _ hg

def Safe (hh : 0 < h) (i : Slot q) (p : Region m) :=
  ∀ k t, p k t → ∀ l r, p l r → Disjoint (chosen (required hh i t)) (revealed q l r)

theorem safe_iff : Safe hh i p ↔ ∀ k t, p k t → (join hh i p).leaves.OutsideWallet t.log k := by
  simp only [Safe,free_iff,disjoint_left,chosen_iff]
  constructor
  · rintro all l r hr x ⟨k,t,ht,on⟩
    exact all k t ht l r hr on
  exact fun all k t ht l r hr _ on ↦ all l r hr ⟨k,t,ht,on⟩

theorem join_valid (real : Real hh i p) (ok : Aligned hh i p) (safe : Safe hh i p)
    (mem : p k t) : (Evidence.byLog q h k t).Valid (join hh i p) :=
  TracePlan.transfer (join_zero real ok mem) (safe_iff.mp safe k t mem)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.SharedRows
