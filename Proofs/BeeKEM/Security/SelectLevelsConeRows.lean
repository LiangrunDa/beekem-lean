module

public import Proofs.BeeKEM.Security.SelectLevelsConeInputs

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {t r : Transcript (User m)} {c j k k' : Nat} {i a : Slot q} {hh : 0 < h}

open Origin

theorem occupied {v : BeeKEM.Sample (User m) P} {b : User m} {τ : Tape P}
    (bound : Bounded q v) (hc : c ∈ v.seen) (target : v.ops c = .update b τ)
    (used : Reserved hh v c (focus a ⟨0,hh⟩)) : a.val+1 ∈ v.net.dag.atEvent c := by
  have back {n : Nat} (yes : n ∈ v.net.dag.atEvent c) (eq : Repeated.slot q n = a) :
      a.val+1 ∈ v.net.dag.atEvent c := by
    rw [← eq,bound.number (v.net.dag.event_subset v.closed hc yes)]
    exact yes
  obtain ⟨src,path,eq⟩ := used
  obtain ⟨_,issued,_⟩ := path.causal v.closed v.honest hc target
  cases src with
  | person x idx =>
    simp only [place] at eq
    cases entry : Archive.entry v.net idx with
    | none => simp [entry,personal,init,focus] at eq
    | some j =>
      have stamp := Archive.entry_some entry
      have mem : idx ∈ v.net.issued (v.net.dag.atEvent c) x := issued.1
      rw [stamp] at mem
      rw [entry] at eq
      exact back (issued_succ_iff.mp mem).1
        (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj eq)))).1
  | layer j d =>
    simp only [place] at eq
    split at eq
    · exact back issued.1 (Prod.mk.inj (Sum.inr.inj (Sum.inr.inj (Option.some.inj eq)))).1
    contradiction
  | spare j d =>
    simp only [place] at eq
    split at eq <;> simp [spare,focus] at eq

theorem required_mem (run : Replay.RealLog q hh k t) (up : IsUpdate t.log (i.val+1))
    (high : 0 < (TracePlan.required hh i t).keep a) : a.val+1 ∈ t.dag.atEvent (i.val+1) := by
  cases run with
  | mk K e f x y w B limit room inj =>
    have log := Roster.aligned_derived (generate m q h hh K e) k (x,y) w B f
    have alloc := allocated_derived hh K e f k x y w B limit room
    obtain ⟨mem,_,_,sent⟩ := Lineage.update hh K e f k x y w B i up
    rw [TracePlan.required_eq hh K e f k i x y w B limit room inj up] at high
    have hit := occupied alloc.bound mem sent (Lineage.marked_zero alloc mem sent high)
    rw [log.graph] at hit
    exact hit

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone
