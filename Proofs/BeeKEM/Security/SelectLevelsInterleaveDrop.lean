module

public import Proofs.BeeKEM.Security.SelectLevelsSharedAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset Links TracePlan
open Lineage (altitude)
open Replay.Mixed (Seed encode)

variable {a b c : Address m q h} {hh : 0 < h} {k l : Nat} {i j : Slot q}
    {t : Transcript (User m)} {C D : Set (Evidence m q h)} {E : Evidence m q h}
    {M : Profile m q} {p : Names.Region m}

def stepSeed (m : Nat) (j : Slot q) (u : Fin h) : Seed m q h :=
  (fun _ ↦ true,fun r ↦ ⟨if r = j then u.val+1 else u.val,by split <;> omega⟩)

theorem graded (m : Nat) (j : Slot q) (u : Fin h) : Retention.Graded (stepSeed m j u) := by
  refine ⟨fun _ _ _ ↦ rfl,fun x y _ ↦ ?_⟩
  simp only [stepSeed]
  split_ifs <;> omega

theorem edge_window (k l : Nat) :
    edge false (Evidence.byLog q h k t) a b ↔ edge false (Evidence.byLog q h l t) a b := by
  rcases a with _|_|⟨j,u⟩ <;> rfl

theorem drops (run : Replay.RealLog q hh k t)
    (link : edge false (Evidence.byLog q h l t) a b) : altitude b < altitude a := by
  rcases a with _|_|⟨j,u⟩
  · exact (Nat.not_lt_zero _ link.1).elim
  · exact (Nat.not_lt_zero _ link.1).elim
  have on : (Retention.asProfile (stepSeed m j u)).mark (focus j u) = true := by
    simp [Retention.asProfile,stepSeed,focus,Profile.mark]
  have yes := forced (Evidence.byLog_unique ((edge_window l 0).mp link))
    (test_of_mark ((graded m j u).valid run) on)
  obtain ⟨early,_,⟨d,lt,_⟩,_⟩ := link
  have pos := Nat.zero_lt_of_lt lt
  rcases b with _|_|⟨r,w⟩
  · exact pos
  · exact pos
  have ne : r ≠ j := (show r.val+1 < j.val+1 from early).ne ∘
    fun eq ↦ congrArg (fun x : Slot q ↦ x.val+1) eq
  simpa only [altitude,Retention.asProfile,stepSeed,Profile.mark,ite_eq_right ne,decide_eq_true_eq] using yes

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Interleave
