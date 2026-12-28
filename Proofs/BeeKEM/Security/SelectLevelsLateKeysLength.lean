module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysBase

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Finset
open Scan (later lastAdd issuedAfter)

theorem filter_length {X Y : Type} (f : X → Option Y) (l : List X)
    (ok : ∀ x ∈ l, (f x).isSome) : (l.filterMap f).length = l.length := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have tail := ih fun y hy ↦ ok _ (List.mem_cons_of_mem x hy)
    have yes := ok x List.mem_cons_self
    cases h : f x with
    | none => simp [h] at yes
    | some => simp [h,tail]

theorem length (N : Network U P) (s : View) (x : U) (k : Nat) :
    (N.archive s x (.last k)).length = min k (N.issued s x).card := by
  rw [Network.archive,filter_length]
  · rw [Retention.keep,List.length_take,Finset.length_sort]
  intro j hj
  exact (mem_filter.mp (issued_of_kept hj)).2

variable {y : BeeKEM.Sample U P} {g : DAG} {qs : List (Query U)}
  {x : U} {s : View} {D : Data U Ω P n} {z : Snapshot U P} {seed : Ω}

theorem earlier (qs : List (Query U)) (s : View) (x : U) (c : Nat) :
    rotations qs s x c ≤ later qs s x (lastAdd qs s x) := by
  apply card_le_card
  intro i hi
  obtain ⟨mem,gt,up⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem,(le_max_right _ _).trans_lt gt,up⟩

theorem before_last (log : Roster.Aligned y g qs) (sub : s ⊆ y.seen)
    (closed : y.net.dag.Closed s) (has : (y.net.issued s x).Nonempty) (c : Nat) :
    rotations qs s x c < (y.net.issued s x).card := by
  obtain ⟨j,mem,init⟩ := log.first_initial sub closed has
  have le := log.initial_limit sub mem init
  apply lt_of_le_of_lt (earlier qs s x c)
  rw [← Scan.after_adds,← log.issued_after sub]
  apply Finset.card_lt_card
  refine ⟨filter_subset _ _, fun bad ↦ ?_⟩
  exact le.not_gt (mem_filter.mp (bad mem)).2

theorem pending_zero (log : Roster.Aligned y g qs) (sub : s ⊆ y.seen)
    (empty : y.net.issued s x = ∅) (c : Nat) : rotations qs s x c = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply le_trans (earlier qs s x c)
  rw [← Scan.after_adds,← log.issued_after sub,empty]
  simp

theorem by_length (log : Roster.Aligned y g qs) (cap : Archive.Captured D seed y k x z)
    (c : Nat) :
    z.held.length ≤ rotations qs z.seen x c ↔ k ≤ rotations qs z.seen x c := by
  rw [cap.held,Archive.heldAt]
  split
  · rename_i h
    rw [pending_zero log cap.subset h]
    cases k <;> simp [Data.pending]
  rename_i h
  have lt := before_last log cap.subset cap.closed (ne_empty_iff_nonempty.mp h) c
  rw [Network.wallet,List.length_map,length]
  omega

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
