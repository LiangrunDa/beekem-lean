module

public import Proofs.BeeKEM.Security.GeneralSelectRequiredMenu

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Timing

open IdealSecret SingleChallenge

variable {U Ω : Type} {P : Suite} {n k d e : Nat} {x y : U}
  {g : DAG} {qs : List (Query U)} {s : View}

def Asked (qs : List (Query U)) (d : Nat) : Prop :=
  ∃ a ctr, Query.challenge a ctr d ∈ qs

def Witness (g : DAG) (qs : List (Query U)) (d : Nat) (x : U) (s : View) : Prop :=
  Asked qs d ∧ ∃ o ∈ s, IsUpdate qs o ∧ ∀ j ∈ g.atEvent d, Query.update x j ∈ qs → o ∉ g.past j

def JoinsBefore (g : DAG) (qs : List (Query U)) (d : Nat) (s : View) (x : U) : Prop :=
  ∀ j ∈ s, Query.update x j ∈ qs → j ∉ g.atEvent d →
    ∀ i ∈ s, ∀ a, Query.add a x i ∈ qs → i < j

def InOrder (qs : List (Query U)) (s : View) (x : U) : Prop :=
  ∀ j ∈ s, Query.update x j ∈ qs → ∀ i ∈ s, ∀ a, Query.add a x i ∈ qs → i < j

theorem InOrder.before (h : InOrder qs s x) (g : DAG) (d : Nat) :
    JoinsBefore g qs d s x := fun _ hj up _ ↦ h _ hj up

theorem Witness.advanced (h : Witness g qs d x s) (safe : BeePred g k qs)
    (leak : Query.compromise x s ∈ qs) : Archive.Advanced g qs k d s := by
  obtain ⟨⟨a, ctr, challenge⟩, i, hi, rot, fresh⟩ := h
  obtain ⟨o, ho, prior⟩ := ctou_covers (g := g) hi rot
  refine fun _ ↦ ⟨o, (ctou_seen ho).1, (ctou_seen ho).2, ?_⟩
  intro old
  obtain ⟨j, up, later, issued⟩ := (safe.classify challenge leak ho).2.1.mp old
  exact fresh _ issued up (before_of_at_before prior later)

theorem Witness.of_latest (asked : Asked qs d) (mem : e ∈ s) (up : Query.update x e ∈ qs)
    (last : Archive.LastRotation g qs d x e) : Witness g qs d x s :=
  ⟨asked, e, mem, ⟨x, up⟩, fun j hj rot before ↦ (g.ranked before).not_ge (last.2 j hj rot)⟩

theorem Witness.of_advanced (asked : Asked qs d) (advanced : Archive.Advanced g qs k d s)
    (pos : 0 < k) : Witness g qs d x s := by
  obtain ⟨i, hi, up, late⟩ := advanced pos
  exact ⟨asked, i, hi, up, fun _ old _ past ↦ late (before_of_before_at past old)⟩

theorem Witness.of_absent (asked : Asked qs d) (seen : ∃ e ∈ s, IsUpdate qs e)
    (absent : ∀ i ∈ g.atEvent d, Query.update x i ∉ qs) : Witness g qs d x s := by
  obtain ⟨e, he, up⟩ := seen
  exact ⟨asked, e, he, up, fun j hj rot ↦ (absent j hj rot).elim⟩

structure Actual (g : DAG) (qs : List (Query U)) : Prop where
  unique : ∀ e, 0 < e → ∀ x y, Query.update x e ∈ qs → Query.update y e ∈ qs → x = y
  past : ∀ e, 0 < e → IsUpdate qs e → ∀ j ∈ g.past e, 0 < j
  positive : ∀ x s, Query.compromise x s ∈ qs → ∀ j ∈ s, 0 < j
  closed : ∀ x s, Query.compromise x s ∈ qs → g.Closed s
  order : ∀ x s, Query.compromise x s ∈ qs → ∀ j ∈ s, Query.update x j ∈ qs →
    Archive.ComparableIn g qs x s j

variable [DecidableEq U] (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n))
  (w : Nat → Bool) (A : Game.Player U (Controller.Reply n (Reply U P)))

theorem actual :
    let t := D.controller.source.game.run A k w ω
    Actual t.dag t.log := by
  have record := Archive.recorded D k ω w A
  refine ⟨?_, ?_, ?_, fun _ _ leak ↦ Archive.closed_of_leak D k ω w A leak,
    fun _ _ leak _ seen up ↦ Archive.comparable D k ω w A leak seen up⟩
  · intro i pos a b ha hb
    obtain ⟨mem, ra⟩ := (record.updates a i ha).resolve_left pos.ne'
    obtain ⟨_, rb⟩ := (record.updates b i hb).resolve_left pos.ne'
    exact (Archive.author mem ra).symm.trans (Archive.author mem rb)
  · rintro i pos ⟨a, ha⟩ j hj
    obtain ⟨mem, _⟩ := (record.updates a i ha).resolve_left pos.ne'
    rw [← D.controller.final_graph] at hj
    exact (D.numbered.present _ j ((D.controller.final A k w ω).closed i mem hj)).1
  · intro x s leak j hj
    exact (D.numbered.present _ j ((Archive.view_of_compromise D k ω w A leak).1 hj)).1

theorem actual_derived (f : Transform Ω n) :
    let t := (D.derived f).game.run A k w ω
    Actual t.dag t.log := by
  rw [Data.adapt_run]
  exact actual D k ω w _

end Proofs.BeeKEM.Security.Live.Wide.Select.Timing
