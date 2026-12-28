module

public import Proofs.BeeKEM.Security.SelectLevelsRecentOrder

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Timing
open Neighborhood (Coord value)
open Replay.Nearby (active mem_active)

open Origin

variable {v : BeeKEM.Sample (User m) P} {t : Transcript (User m)}
    {x : Draw P m q h} {hh : 0 < h} {b u : User m} {τ : Tape P}
    {c j l : Nat} {i : Slot q} {p : P.PK}

theorem prior_subset (g : DAG) (s : View) (n : Nat) : g.prior^[n] s ⊆ s := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (filter_subset _ _).trans ih

theorem prior_length (g : DAG) (s : View) (n : Nat) (yes : (g.prior^[n] s).Nonempty) :
    n < s.card := by
  induction n generalizing s with
  | zero => exact card_pos.mpr yes
  | succ n ih =>
    rw [Function.iterate_succ_apply] at yes
    have pos := yes.mono (prior_subset g _ _)
    exact (Nat.succ_le_of_lt (ih _ yes)).trans_lt (card_lt_card (g.prior_lt
      (pos.mono (filter_subset _ _))))

def Ordered (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ n < (t.dag.atEvent (i.val+1)).card, let s := t.dag.prior^[n] (t.dag.atEvent (i.val+1))
    t.dag.Fork s → Follows t (t.dag.batch s)

def NoDeletion (i : Slot q) (t : Transcript (User m)) : Prop :=
  ∀ j ∈ t.dag.atEvent (i.val+1), leaves t j = none

theorem NoDeletion.ordered (no : NoDeletion i t) : Ordered i t := by
  intro n _ s _ r _ _
  have free (j : Nat) (mem : j ∈ t.dag.batch s) : leaves t j = none :=
    no _ (prior_subset t.dag _ n (t.dag.batch_sub _ mem))
  refine .inr ⟨fun j mem _ _ del ↦ ?_,fun _ _ _ d mem _ _ _ del ↦ ?_⟩
  · rw [free j mem] at del
    contradiction
  rw [free d mem] at del
  contradiction

theorem ordered_iff (log : Roster.Aligned v t.dag t.log)
    (mem : i.val+1 ∈ v.seen) :
    Ordered i t ↔ OrderedBatches v.net (v.net.dag.atEvent (i.val+1)) := by
  have sub := v.net.dag.event_subset v.closed mem
  rw [log.graph] at sub
  unfold OrderedBatches
  rw [log.graph]
  have same (n : Nat) :
      let s := t.dag.prior^[n] (t.dag.atEvent (i.val+1))
      FollowsRemovals v.net (t.dag.batch s) ↔ Follows t (t.dag.batch s) :=
    follows_iff log ((t.dag.batch_sub _).trans ((prior_subset _ _ n).trans sub))
  constructor
  · intro ok n s fork
    exact (same n).mpr (ok n (prior_length _ _ _ fork.1) fork)
  intro ok n _ s fork
  exact (same n).mp (ok n fork)

theorem ordered_current (alloc : Allocated hh x v) (inj : Function.Injective (table x))
    (log : Roster.Aligned v t.dag t.log) (created : Query.create v.net.creator 0 ∈ t.log)
    (mem : i.val+1 ∈ v.seen) (sent : v.ops (i.val+1) = .update u τ)
    (once : SingleEntry t) (order : Ordered i t) :
    ∀ b, Ancestor.Current v.net v.ops v.seen (i.val+1) b := by
  have unique := fresh alloc inj log created once
  have ok := ((ordered_iff log mem).mp order).checked (v.net.dag.event_subset v.closed mem)
    (v.net.dag.event_closed _) v.honest unique
  exact fun _ ↦ ok.current v.closed v.honest unique mem sent
end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.TracePlan
