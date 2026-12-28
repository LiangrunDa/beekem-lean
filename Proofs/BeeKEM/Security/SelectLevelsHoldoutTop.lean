module

public import Proofs.BeeKEM.Security.SelectLevelsSharedSampleAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset
open Replay.Mixed (Seed encode)
open TracePlan (Contains)
open Evidence (Stronger gather)
open Interleave (advice encode_eq)

variable {Ω I X : Type} {v : Bool → Ω → X} {p : X → Prop} {k r N L : Nat}

variable {C : Set (Evidence m q h)} {i : Slot q}

def dimension (m : Nat) (i : Slot q) := (m+1) + (i.val+1)

def Greatest (i : Slot q) (A : Finset (Seed m q h)) (c : Seed m q h) : Prop :=
  c ∈ A ∧ ∀ b ∈ A, Contains (encode i c) (encode i b)

noncomputable def top (i : Slot q) (A : Finset (Seed m q h)) : Seed m q h := by
  classical
  exact if yes : ∃ c, Greatest i A c then Classical.choose yes else (fun _ ↦ false,fun _ ↦ 0)

theorem top_eq {A : Finset (Seed m q h)} {c : Seed m q h} (ok : Greatest i A c) :
    encode i (top i A) = encode i c := by
  classical
  have yes : ∃ b, Greatest i A b := ⟨c,ok⟩
  have good : Greatest i A (top i A) := by
    simp only [top,dite_eq_left yes]
    exact Classical.choose_spec yes
  exact Contains.eq (good.2 c ok.1) (ok.2 _ good.1)

theorem contains_trim {M : Profile m q} {b : Seed m q h}
    (strong : Stronger h (i.val+1) M (encode i b)) :
    Contains (Evidence.trim h i M) (encode i b) := by
  refine ⟨strong.1,fun j ↦ ?_⟩
  by_cases le : j ≤ i
  · have high := strong.2 j (Nat.lt_succ_of_le le)
    have cap := Replay.Mixed.cap i b j
    rw [min_eq_left cap] at high
    simpa only [Evidence.trim,ite_eq_left le] using le_min high cap
  have gt : i < j := lt_of_not_ge le
  simp [encode,gt.ne',gt.not_gt]

theorem compress (ne : C.Nonempty) (joint : Evidence.Joint C i) :
    ∃ W : Finset (Evidence m q h), (↑W : Set (Evidence m q h)) ⊆ C ∧
      W.card ≤ dimension m i ∧ ∀ A : Finset (Seed m q h),
      (∀ c, (∀ E ∈ C, E.Valid (encode i c)) → c ∈ A) →
      (∀ c ∈ A, ∀ E ∈ W, E.Valid (encode i c)) →
      ∀ E ∈ C, E.Valid (encode i (top i A)) := by
  obtain ⟨W,sub,le,maximal⟩ := Evidence.finite_witness ne i
  let M := (gather C).optimal
  obtain ⟨N,deep,ok⟩ := joint
  have high : h ≤ M.keep i := by
    have hi := (maximal N (fun E mem ↦ ok E (sub mem))).2 i (Nat.lt_succ_self _)
    rwa [min_eq_right deep] at hi
  have valid : ∀ E ∈ C, E.Valid M :=
    (Evidence.gather_valid (gather C).optimal_le).mp (gather C).optimal_valid
  have works (E : Evidence m q h) (mem : E ∈ C) : E.Valid (encode i (advice h M)) := by
    rw [encode_eq high]
    exact (valid E mem).trim i
  refine ⟨W,sub,le,fun A first last ↦ ?_⟩
  have greatest : Greatest i A (advice h M) := by
    refine ⟨first _ works,fun b mem ↦ ?_⟩
    rw [encode_eq high]
    exact contains_trim (maximal _ (last b mem))
  rw [top_eq greatest]
  exact works

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Holdout
