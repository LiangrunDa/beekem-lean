module

public import Proofs.BeeKEM.Security.ScreenMatch
public import Proofs.BeeKEM.Security.LiveTaggedRead
public import Proofs.BeeKEM.Security.ConcurrentPath

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Screen

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

open MeasureTheory Batch.Path

def challengeAt (c : Nat) : Query U → Bool
  | .challenge _ _ i => decide (i = c)
  | _ => false

def updateAt (c : Nat) : Query U → Bool
  | .update _ i => decide (i = c)
  | _ => false

def Marked (i : Nat) (t : Transcript U) : Prop :=
  (∃ u c, Query.challenge u c (i+1) ∈ t.log) ∧ IsUpdate t.log (i+1)

theorem marked_iff (i : Nat) (t : Transcript U) :
    (t.log.any (challengeAt (i+1)) && t.log.any (updateAt (i+1))) = true ↔ Marked i t := by
  simp only [Bool.and_eq_true, List.any_eq_true, Marked, IsUpdate]
  constructor
  · rintro ⟨⟨r, hr, c⟩, ⟨s, hs, a⟩⟩
    constructor
    · cases r with
      | challenge u j k =>
        obtain rfl := of_decide_eq_true (show decide (k = i+1) = true from c)
        exact ⟨u, j, hr⟩
      | _ => contradiction
    · cases s with
      | update u k =>
        obtain rfl := of_decide_eq_true (show decide (k = i+1) = true from a)
        exact ⟨u, hs⟩
      | _ => contradiction
  · rintro ⟨⟨u, j, m⟩, ⟨v, h⟩⟩
    exact ⟨⟨_, m, by simp [challengeAt]⟩, ⟨_, h, by simp [updateAt]⟩⟩

variable [DecidableEq U]

def Accept (k i : Nat) (t : Transcript U) : Prop := Game.Accept k true t ∧ Marked i t

def judge (k i : Nat) (t : Transcript U) : Bool :=
  verdict k t && (t.log.any (challengeAt (i+1)) && t.log.any (updateAt (i+1)))

theorem judge_iff (k i : Nat) (t : Transcript U) : judge k i t = true ↔ Accept k i t := by
  rw [judge, Bool.and_eq_true, marked_iff]
  exact and_congr (verdict_iff k t) Iff.rfl

variable (D : Data U Ω P n) (f : Transform Ω n) (B : Ω → Game.Player U (Archive.Response U P n))
    (k : Nat)

theorem mark (i : Nat) (b : Bool) :
    Position.event (D.derivedView f B k) (Game.Accept k true) i b =
    Position.event (D.derivedView f B k) (Accept k i) i b := by
  ext ω
  simp only [Position.event, Set.mem_ofPred_eq]
  cases hit : (D.derivedView f B k ω.1).probe i ω.2 with
  | none => rfl
  | some a =>
    obtain ⟨v, go⟩ := a
    obtain ⟨u,c,actual⟩ := D.derived_probe f k (B ω.1) ω.1 i ω.2 hit
    exact ⟨fun h ↦ ⟨h, ⟨u,c,(actual _).1⟩, u, (actual _).2⟩, fun h ↦ h.1⟩

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

noncomputable def slice (i : Nat) (b : Bool) : ℝ :=
  (law μ (uniform n)).real
    (Position.stage (D.derivedView f B k) (Accept k i) (if b then i else i+1))

theorem sum {q : Nat} (queries : ∀ x, Game.QueryBound (B x) q) :
    diff (fun b ↦ (law μ (uniform n)).real (D.derivedEvent f B k b)) =
    ∑ i : Fin q, diff (slice D f B k μ i.val) := by
  have once : ∀ x, (D.derivedView f B k x).Once (fun _ ↦ True) :=
    fun x ↦ (D.publicInputs x).tree_once (B x) k _
  simp only [diff, D.derived_first, measureReal_def, D.derived_last f B k μ queries]
  refine (Position.sum (Game.Accept k true) once (law μ (uniform n)) q).trans ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mark D f B k, mark D f B k]
  exact (Position.step (Accept k i.val) once (law μ (uniform n)) i.val).symm

end Proofs.BeeKEM.Security.Live.Screen
