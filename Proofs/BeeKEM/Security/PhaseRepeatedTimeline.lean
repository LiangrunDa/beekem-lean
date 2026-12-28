module

public import Proofs.BeeKEM.Security.PhaseRepeatedBlock

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

def elapsed : List Nat → Nat
  | [] => 0
  | r :: rs => (r+1) + elapsed rs

def timeline (a : U) : Nat → View → List Nat → List (Query U)
  | _, _, [] => []
  | d, s, r :: rs => blockLog a d r (s ∪ Finset.Ico d (d+r)) ++
      timeline a (d+r+1) (s ∪ Finset.Ico d (d+r+1)) rs

def history (a b : U) (xs : List U) (s : View) (rs : List Nat) :=
  firstLog a b xs ++ timeline a (xs.length+6) s rs

theorem timeline_count (a : U) (s : View) (d : Nat) (rs : List Nat) :
    challengeCount (timeline a d s rs) = rs.length := by
  induction rs generalizing d s with
  | nil => rfl
  | cons r rs ih =>
    rw [timeline, List.length_cons]
    change List.countP _ _ = _
    rw [List.countP_append]
    exact (congrArg₂ Nat.add (block_count ..) (ih _ _)).trans (Nat.add_comm _ _)

theorem first_count (good : (a :: b :: xs).Nodup) :
    challengeCount (firstLog a b xs) = 2 := by
  have eq := Growing.challenge_count good 0 ∅ ∅
  simpa [Growing.log,turns,challengeCount,Query.isChallenge] using eq

theorem history_count (good : (a :: b :: xs).Nodup) (s : View) (rs : List Nat) :
    challengeCount (history a b xs s rs) = 2 + rs.length := by
  unfold history challengeCount
  rw [List.countP_append]
  exact congrArg₂ Nat.add (first_count good) (timeline_count ..)

def Enough (k : Nat) : Rounds → Prop
  | .done _ => True
  | .again r next => k ≤ r ∧ ∀ z, Enough k (next z)

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits (n+1)) (t : Nat → Bits (n+1)) (w : Nat → Bool)
variable {d : Nat} {v : View} {us : List U} {seen : Finset (U × Nat)}
    {g : Public.Group U P}

theorem rotate_plus (a : U) (i j : Nat) :
    rotate I g a (i+j) = rotate I (rotate I g a i) a j := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Nat.add_succ,rotate,ih]; rfl

def resolve (a : U) : Rounds → Public.Group U P → Nat → List Nat × Bool
  | .done guess, _, _ => ([],guess)
  | .again r next, g, j =>
    let bit := (if w j then out (Round.address (rotate I g a r) a) else t j) 0
    let y := resolve a (next bit) (rotate I g a (r+1)) (j+1)
    (r :: y.1, y.2)

theorem resolve_enough (L : Rounds) (ok : Enough k L) (j : Nat) :
    ∀ r ∈ (resolve I out t w a L g j).1, k ≤ r := by
  induction L generalizing g j with
  | done => intro r h; contradiction
  | again r next ih =>
    rw [resolve]
    intro u mem
    rcases List.mem_cons.mp mem with rfl | tail
    · exact ok.1
    · exact ih _ (ok.2 _) _ _ tail

theorem trace_rounds (ok : Running a v us d g seen) (L : Rounds) (j : Nat) :
    let y := resolve I out t w a L g j
    trace I out t w k j (some g,seen) (continueAt a L d) =
      ⟨(rotate I g a (elapsed y.1)).net.dag,timeline a d (g.inbox a) y.1,y.2,false⟩ := by
  induction L generalizing g seen d j with
  | done => rfl
  | again r next ih =>
    simp only [continueAt, trace_run _ _ _ _ _ (run_block I k ok r),
      block_count,flag_block _ _ _ _ _ ok,resolve]
    rw [ih _ (Cycles.next I ok r)]
    simp only [timeline,elapsed,front,rotate.inbox,ok.rank]
    rw [rotate_plus I a (r+1)]
    rfl

def result (a b : U) (xs : List U) (choose : Bool → Rounds) (g : Public.Group U P) :=
  resolve I out t w a (choose (flag I k out t w (none,∅) 0 (firstPhase a b xs) false)) g 2

def last (I : Public.Inputs U P) (a : U) (g : Public.Group U P) (rs : List Nat) :=
  rotate I g a (elapsed rs)

theorem actor_trace (good : (a :: b :: xs).Nodup) (choose : Bool → Rounds) :
    ∃ v g, Growing.Joined a b xs v (xs.length+4) g ∧
      let y := result I k out t w a b xs choose g
      trace I out t w k 0 (none,∅) (actor a b xs choose (.inl (.ready I.initial))) =
        ⟨(last I a g y.1).net.dag, history a b xs g.seen y.1,y.2,false⟩ := by
  obtain ⟨v,g,start,joined,ready⟩ := initial I k good
  refine ⟨v,g,joined,?_⟩
  simp only [actor,trace_run _ _ _ _ _ start,first_count good,trace_rounds _ _ _ _ _ ready,
    joined.sync a List.mem_cons_self]
  rfl

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
