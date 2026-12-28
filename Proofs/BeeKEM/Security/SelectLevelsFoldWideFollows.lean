module

public import Proofs.BeeKEM.Security.SelectLevelsFoldPivotAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

namespace Storage

open Agreement
open Phase.Private.Single
open Reserve (Covers Protects skip tip)
open EndFilter (Test)

variable {Ω : Type} {k Q : Nat} {i : Slot q} {p : Instant.Rule (User m)} {F : Test (User m)}
    {t : Transcript (User m)} {x : User m}

variable {j : Slot q} {N R : Nat} {b : User m}

namespace Many

variable {u : Transcript (User m)} {lo hi : Nat} {B : Fin R → Table m q}

structure Follows (t u : Transcript (User m)) : Prop where
  dag : u.dag = t.dag
  edits : List.Forall₂ Phase.Weakens t.log u.log
  asked : ∀ i, Screen.Marked i u → Screen.Marked i t

theorem follows (sim : Phase.Captures lo hi 0 k [] t u) : Follows t u := by
  have log : u.log = Phase.window lo hi t.log := sim.2.1
  refine ⟨sim.1,log.symm ▸ Phase.window_weakens lo hi t.log,?_⟩
  intro i h
  rw [Screen.Marked,log,Phase.window_update] at h
  obtain ⟨⟨x,c,yes⟩,up⟩ := h
  exact ⟨⟨x,c,((Phase.window_hit ..).mp yes).mem⟩,up⟩

namespace Follows
variable (sim : Follows t u)
include sim

theorem last_eq (i : Slot q) (x : User m) : last i t x = last i u x := by
  rw [last,last,Reserve.tip,Reserve.tip,sim.dag,Phase.updates sim.edits]

theorem after_eq (s : View) (x : User m) (e : Nat) :
    Scan.issuedAfter t.log s x e = Scan.issuedAfter u.log s x e := by
  have eq : Scan.personalEvents t.log s x = Scan.personalEvents u.log s x := by
    ext j
    simp only [Scan.mem_personalEvents,← Scan.mem_joins,← Scan.mem_updates,
      Phase.updates sim.edits,Phase.joins sim.edits]
  rw [Scan.issuedAfter,Scan.issuedAfter,eq]

theorem due_eq (k : Nat) (i : Slot q) (x : User m) (j : Slot q) :
    due k i t x j = due k i u x j := by
  rw [Bool.eq_iff_iff,due_iff,due_iff]
  simp only [← Scan.mem_leaks,← Scan.mem_updates,Phase.updates sim.edits,
    Phase.leaks sim.edits,sim.after_eq]

theorem matches_iff {A : Table m q} : Matches A k i t ↔ Matches A k i u := by
  simp only [Matches,sim.last_eq,sim.due_eq]

end Follows

def All (B : Fin R → Table m q) (k : Nat) (t : Transcript (User m)) : Prop :=
  ∀ i : Slot q, Screen.Marked i.val t → ∃ a, Matches (B a) k i t

theorem All.follows (yes : All B k t) (h : Follows t u) : All B k u := by
  intro i mark
  obtain ⟨a,ok⟩ := yes i (h.asked _ mark)
  exact ⟨a,h.matches_iff.mp ok⟩

end Many

end Storage

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
