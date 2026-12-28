module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

theorem filter_take {X Y : Type} (f : X → Option Y) (l : List X)
    (ok : ∀ x ∈ l, (f x).isSome) (k : Nat) :
    (l.take k).filterMap f = (l.filterMap f).take k := by
  induction l generalizing k with
  | nil => simp
  | cons x l ih =>
    cases k with
    | zero => simp
    | succ k =>
      have tail := ih (fun y hy ↦ ok _ (List.mem_cons_of_mem x hy)) k
      have yes := ok x List.mem_cons_self
      cases h : f x with
      | none => simp [h] at yes
      | some => simp [h,tail]

variable {b : Nat}

theorem archive (N : Network U P) (s : View) (x : U) (le : b ≤ k) :
    N.archive s x (.last b) = (N.archive s x (.last k)).take b := by
  have issued : ∀ i ∈ (N.issued s x).sort (· ≥ ·), (N.personal x i).isSome :=
    fun i hi ↦ (Finset.mem_filter.mp ((Finset.mem_sort _).mp hi)).2
  rw [Network.archive,Network.archive,Retention.keep,Retention.keep,
    filter_take _ _ issued,filter_take _ _ issued,List.take_take,min_eq_left le]

variable (D : Data U Ω P n)

omit [DecidableEq U] in
theorem pending (seed : Ω) (x : U) (le : b ≤ k) :
    D.pending seed b x = (D.pending seed k x).take b := by
  simp only [Data.pending,List.take_take,min_eq_left le]

theorem keys (s : Live.State U Ω P) (x : U) (le : b ≤ k) :
    D.personalKeys s b x = (D.personalKeys s k x).take b := by
  rcases s with ⟨seed,_|g⟩
  · exact pending D seed x le
  simp only [Data.personalKeys]
  split
  · exact pending D _ _ le
  rw [Network.wallet,Network.wallet,archive _ _ _ le,List.map_take]

theorem snapshot (s : Live.State U Ω P) (x : U) (le : b ≤ k) :
    D.snapshot s b x = {D.snapshot s k x with held := (D.snapshot s k x).held.take b} := by
  simp only [Data.snapshot,keys D _ _ le]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow
