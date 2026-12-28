module

public import Proofs.BeeKEM.Security.PhaseRepeatedPlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Cycles

open Growing Live.Wave IdealSecret

variable {U : Type} {P : Suite} {n k q r j : Nat} {a b : U} {xs : List U}

def Quiet : Request U → Prop
  | .challenge .. | .reveal .. => False
  | _ => True

def front (xs : List (Query U)) (y : Transcript U) : Transcript U :=
  {y with log := xs ++ y.log}

variable [DecidableEq U] (I : Public.Inputs U P) (k : Nat)
    (out : Public.Root U P → Bits (n+1)) (t : Nat → Bits (n+1)) (w : Nat → Bool)

def flag (s : Public.State U P) (j : Nat) (rs : List (Request U)) (v : Bool) :=
  (responses I k out t w s j rs).foldl mix v

theorem trace_walk (next : Bool → Play U P (n+1)) (s : Public.State U P)
    (j : Nat) (rs : List (Request U)) (v : Bool) :
    trace I out t w k j s (walk next rs v) =
      front (Wave.record I k s rs)
        (trace I out t w k (j + challengeCount (Wave.record I k s rs)) (feed I k s rs)
          (next (flag I k out t w s j rs v))) := by
  induction rs generalizing j s v with
  | nil => rfl
  | cons y rs ih =>
    have auto : (I.plain k s y).autoWin = false := by cases y <;> rfl
    have cost : (if (y.record (I.plain k s y)).isChallenge then 1 else 0) = y.cost := by
      cases y <;> rfl
    rw [walk,trace]
    dsimp only
    rw [ih]
    simp only [Wave.record,challengeCount_cons,cost,← Nat.add_assoc,feed,List.foldl_cons,
      Transcript.record,auto,Bool.false_or,front,flag,responses,List.cons_append]

theorem trace_run {s z : Public.State U P} {rs : List (Request U)} {qs : List (Query U)}
    (run : Run I k s rs z qs) (next : Bool → Play U P (n+1)) (j : Nat) (v : Bool) :
    trace I out t w k j s (walk next rs v) =
      front qs (trace I out t w k (j + challengeCount qs) z
        (next (flag I k out t w s j rs v))) := by
  rw [trace_walk,run.log,run.state]

theorem flag_append (s : Public.State U P) (j : Nat) (rs ys : List (Request U)) (v : Bool) :
    flag I k out t w s j (rs ++ ys) v =
      flag I k out t w (feed I k s rs) (j + challengeCount (Wave.record I k s rs)) ys
        (flag I k out t w s j rs v) := by
  rw [flag,responses_split,List.foldl_append]
  rfl

theorem flag_quiet (s : Public.State U P) (j : Nat) (rs : List (Request U)) (v : Bool)
    (quiet : ∀ y ∈ rs, Quiet y) : flag I k out t w s j rs v = v := by
  induction rs generalizing j s with
  | nil => rfl
  | cons y rs ih =>
    have zero : mix v (Public.responseAt out t w j y (I.plain k s y)) = v := by
      have ok := quiet y List.mem_cons_self
      cases y <;> first | contradiction | exact Bool.xor_false v
    simp only [flag,responses,List.foldl_cons,zero]
    exact ih _ _ (fun r mem ↦ quiet r (List.mem_cons_of_mem _ mem))

omit [DecidableEq U] in
theorem setup_quiet (a b : U) (xs : List U) : ∀ y ∈ Growing.setup a b xs, Quiet y := by
  induction xs with
  | nil => simp [Growing.setup,beginAt,sent,added,sendTo,Quiet]
  | cons y ys ih =>
    intro r hr
    rcases List.mem_append.mp hr with old | new
    · exact ih _ old
    rcases List.mem_cons.mp new with rfl | sent
    · trivial
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp sent
    trivial

omit [DecidableEq U] in
theorem exchange_quiet (a b : U) (xs : List U) (d : Nat) :
    ∀ y ∈ exchange a b xs d, Quiet y := by
  intro r hr
  rcases List.mem_append.mp hr with left | right
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp left
    trivial
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp right
    trivial

theorem first_flag (good : (a :: b :: xs).Nodup) :
    ∃ g, Prepared a b xs g ∧
      flag I k out t w (none,∅) 0 (firstPhase a b xs) false =
      ((returned out t w 0 a (xs.length+4) (g.net.materialize g.seen) 0) ^^
       (returned out t w 1 b (xs.length+5) (g.net.materialize g.seen) 0)) := by
  obtain ⟨g,start,h⟩ := prepare I k good
  refine ⟨g,h,?_⟩
  rw [firstPhase,flag_append,flag_quiet _ _ _ _ _ _ _ _ _ (exchange_quiet _ _ _ _),
    flag_append,start.state,start.log,setup_count good,flag_quiet _ _ _ _ _ _ _ _ _ (setup_quiet _ _ _)]
  rw [flag,Nat.zero_add,pair_responses I k out t w h]
  simp [middle,mix,digit]

end Cycles
end Proofs.BeeKEM.Security.Live.Phase
