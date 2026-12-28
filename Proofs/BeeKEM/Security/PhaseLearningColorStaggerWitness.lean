module

public import Proofs.BeeKEM.Security.PhaseLearningColorStaggerVote

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger

open Wide
open HeldOut (Trace)
open IdealSecret SingleChallenge
open Cost (Tick)
open LocalCycles (pattern names Reached choices)
open LocalCycles.Meter

variable {m n k q p d : Nat} {P : Suite} {Ω : Type}

def ConcurrentPair (T : Trace m) (a b : User m) : Prop :=
  ∃ i j c e s t, Query.compromise a s ∈ T.log ∧ Query.compromise b t ∈ T.log ∧
    Query.challenge a c i ∈ T.log ∧ Query.challenge b e j ∈ T.log ∧
    s = T.dag.past i ∧ t = T.dag.past j ∧ Concurrent T.dag i j

structure Evidence (k : Nat) (work : List (User m)) (T : Trace m) : Prop where
  success : Game.Accept k true T
  steps : names T = work
  count : challengeCount T.log = work.length + 1
  pair : ∀ a ∈ work, ∀ b ∈ work, a ≠ b → ConcurrentPair T a b

def Team.allows (t : Team m) (k : Nat) (work : List (User m)) : Prop :=
  t.pass k ∧ t.rounds = work.length ∧ work ⊆ t.people

def ballotAt (n : Nat) (work : List (User m)) (i : Nat) : Set (Bits (n+1)) :=
  if h : i < work.length then {Binary.label (n+1) (work.get ⟨i,h⟩)}
  else {v | v 0 = true}

def replies (n : Nat) (work : List (User m)) :=
  Set.pi (↑(Finset.range (work.length+1)) : Set Nat) (ballotAt n work)

theorem Team.choices {t : Team m} {work : List (User m)} {ys : Nat → Bits (n+1)}
    (room : m+1 ≤ 2^(n+1)) (ok : t.allows k work) (hit : ys ∈ replies n work) :
    choices (t.pick (n+1)) ys 0 t.rounds = work := by
  unfold LocalCycles.choices
  rw [ok.2.1]
  refine ((List.ofFn_inj (g := work.get)).mpr ?_).trans (List.ofFn_get work)
  funext i
  have atI := hit i.val (Finset.mem_range.mpr (Nat.lt_succ_of_lt i.isLt))
  have eq : ys i = Binary.label (n+1) (work.get i) := by
    simpa only [ballotAt,dite_eq_left i.isLt,Fin.eta,Set.mem_singleton_iff] using atI
  rw [Nat.zero_add,eq]
  exact Binary.pick_of_mem room (ok.2.2 (List.get_mem work i))

namespace Ballot

variable (B : Ballot P n m) (D : Data (User m) Ω P (n+1)) (f : Transform Ω (n+1))
    {work : List (User m)} {x : Ω} {ys : Nat → Bits (n+1)}

theorem evidence_iff :
    Evidence k work (B.play D f k x ys) ↔
      names (B.play D f k x ys) = work ∧ Game.Accept k true (B.play D f k x ys) := by
  refine ⟨fun hit ↦ ⟨hit.steps,hit.success⟩,?_⟩
  rintro ⟨rfl,win⟩
  have run := (B.reached D f k x ys).1
  refine ⟨win,rfl,?_,?_⟩
  · rw [run.names_eq,run.count]
  rw [run.names_eq]
  exact fun _ ha _ hb ne ↦ run.together ha hb ne

theorem required (hit : Evidence k work (B.play D f k x ys)) :
    (B.team D x).allows k work := by
  have ok := (B.accepted_iff D f k x ys).mp hit.success
  rw [←hit.steps,(B.reached D f k x ys).1.names_eq]
  exact ⟨ok.1,by rw [LocalCycles.choices,List.length_ofFn],LocalCycles.choices_sub _ _ _ _⟩

theorem authentic (room : m+1 ≤ 2^(n+1)) (ok : (B.team D x).allows k work)
    (hit : ys ∈ replies n work) : Evidence k work (B.play D f k x ys) := by
  apply (B.evidence_iff D f).mpr
  refine ⟨(B.reached D f k x ys).1.names_eq.trans (Team.choices room ok hit),
    (B.accepted_iff D f k x ys).mpr ⟨ok.1,?_⟩⟩
  rw [ok.2.1]
  simpa only [ballotAt,dite_eq_right (lt_irrefl _),Set.mem_ofPred_eq] using
    hit work.length (Finset.mem_range.mpr (Nat.lt_succ_self _))

end Ballot

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Polar.Stagger
