module

public import Mathlib.Data.Finset.Sum

public import Proofs.BeeKEM.Security.SelectLevelsMixed

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Neighborhood (Coord)
open Finset

open Cover (touched)

variable {s : Finset (Coord m q)} {i j a : Slot q} {x : Seed m q h} {g : DAG}
  {qs : List (Query (User m))} {u : User m} {M : Profile m q} {k : Nat}

theorem initial_mem (le : j ≤ i) (req : (rosterLeast g qs j).initial u = true) :
    Sum.inl u ∈ touched i qs := by
  obtain ⟨b,path,leaf⟩ := rosterLeast_initial.mp req
  have l : b ≤ j := (rosterDescent g qs).le path
  exact Cover.of_initial (l.trans le) leaf.1

theorem update_mem (le : j ≤ i) (lt : a < j) (req : (rosterLeast g qs j).row a = true) :
    Sum.inr a ∈ touched i qs := by
  have path := rosterLeast_row.mp req
  rcases path.cases_tail with eq | ⟨_,_,_,_,_,_,_,up,_⟩
  · exact (lt.ne eq).elim
  exact Cover.of_update (lt.trans_le le) up

theorem Agrees.keep (agree : Agrees s M x) (lt : j < i) (mem : Sum.inr j ∈ s) :
    (encode i x).keep j = M.keep j := by
  simp [encode,lt.ne,lt,agree.2 j (mem_toRight.mpr mem)]

variable (agree : Agrees (touched i qs) M x)

include agree

theorem Agrees.update (target : M.keep i = h) (active : 0 < (encode i x).keep j)
    (up : Query.update u (j.val+1) ∈ qs) : j ≤ i ∧ (encode i x).keep j = M.keep j := by
  rcases lt_trichotomy j i with lt|eq|gt
  · exact ⟨lt.le,agree.keep lt (Cover.of_update lt up)⟩
  · subst j
    exact ⟨le_rfl,(deep i x).trans target.symm⟩
  simp [encode,gt.ne',gt.not_gt] at active

theorem Agrees.protect {d : Address m q h} (le : j ≤ i) (early : old j d)
    (on : (rosterLeast g qs j).mark d = true) (yes : M.mark d = true) :
    (encode i x).mark d = true := by
  rcases d with u | _ | ⟨l,b⟩
  · exact (agree.1 u (mem_toLeft.mpr (initial_mem le on))).trans yes
  · rfl
  have lt : l < j := early
  have eq := agree.keep (lt.trans_le le) (update_mem le lt on)
  simpa only [Profile.mark,eq] using yes

theorem Agrees.wallet (target : M.keep i = h) (free : M.leaves.OutsideWallet qs k) :
    (encode i x).leaves.OutsideWallet qs k := by
  intro b v leak
  obtain ⟨init,rows⟩ := free b v leak
  constructor
  · intro yes
    exact init ((agree.1 b (mem_toLeft.mpr (Cover.of_leak leak))).symm.trans yes)
  intro j mark seen up
  have pos : 0 < (encode i x).keep j := of_decide_eq_true mark
  exact rows j (decide_eq_true (pos.trans_eq (agree.update target pos up).2)) seen up

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Replay.Mixed
