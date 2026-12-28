module

public import Proofs.BeeKEM.Security.LiveAgreementFinal
public import Proofs.BeeKEM.Security.LiveAgreementAudit
public import Proofs.BeeKEM.Security.LiveMonitorCode
public import Proofs.BeeKEM.Security.CostPredicate

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe

open Cost (Tick)
open IdealSecret SingleChallenge Wide.Select.Common.Pack

variable {U Ω R : Type} {P : Suite} {n k j q : Nat}

structure State (U : Type) where
  s : Syntax.State U
  logRev : List (Query U)

def start : State U := ⟨none,[]⟩

def State.log (v : State U) := v.logRev.reverse

def State.dag (v : State U) := Syntax.dag v.s

variable [DecidableEq U]

def step (v : State U) (r : Request U) : Tick (State U) :=
  let a := Syntax.step v.s r
  ⟨⟨a.state,r.record a :: v.logRev⟩,15⟩

theorem step_log (v : State U) (r : Request U) :
    (step v r).value.log = v.log ++ [r.record (Syntax.step v.s r)] := by
  simp only [step,State.log,List.reverse_cons]

def run (v : State U) : List (Request U) → Tick (State U)
  | [] => ⟨v,1⟩
  | r :: rs =>
    let next := step v r
    let tail := run next.value rs
    ⟨tail.value,next.steps+tail.steps+1⟩

theorem run_steps (v : State U) (rs : List (Request U)) :
    (run v rs).steps = Cost.scanBound rs.length 15 := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih =>
    simp only [run,ih,step,Cost.scanBound,List.length_cons,Nat.succ_mul]
    omega

theorem run_append (v : State U) (rs rest : List (Request U)) :
    (run v (rs ++ rest)).value = (run (run v rs).value rest).value := by
  induction rs generalizing v with
  | nil => rfl
  | cons r rs ih => exact ih _

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
  {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
  {st : Backend U Ω P} {a : Strategy U (Response U P n)} {v : State U}
  {pre tail : List (Frame U Ω P n)}

def strip (s : Live.State U Ω P) : Syntax.State U := s.project.map Syntax.project

structure Fits (D : Data U Ω P n) (seed : Ω) (s : Live.State U Ω P) (v : State U)
    (qs : List (Query U)) : Prop where
  sourced : D.Sourced s
  original : s.seed = seed
  shadow : v.s = strip s
  log : v.log = qs

theorem fits_start (D : Data U Ω P n) (seed : Ω) :
    Fits D seed ⟨seed,none⟩ start [] :=
  ⟨D.empty_sourced _,rfl,rfl,rfl⟩

theorem Fits.dag {s : Live.State U Ω P} {seed : Ω} {qs : List (Query U)}
    (ok : Fits D seed s v qs) : v.dag = (D.sample s).net.dag := by
  rw [State.dag,ok.shadow]
  exact (Syntax.dag_project (project (s,∅))).trans (D.project_graph _)

theorem record (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n))
    (st : Backend U Ω P) (r : Request U) (b : Bool)
    (src : D.Sourced st.1.1) (seed : st.1.1.seed = ω.1) :
    r.record (Syntax.step (strip st.1.1) r) =
      r.record (D.controller.source.game.call k ω st r (resulting r b)) := by
  have eq := D.plain_record st.1 k r src
  rw [seed] at eq
  change r.record (Syntax.step (Syntax.state (project st.1)) r) = _
  rw [Syntax.record (D.publicInputs ω.1) k,eq]
  cases r <;> cases b <;> rfl

theorem Fits.step {qs : List (Query U)}
    (ok : Fits D ω.1 st.1.1 v qs) (f : Transform Ω n) (k : Nat) (r : Request U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    Fits D ω.1 ans.state.1.1 (Observe.step v r).value (qs ++ [r.record ans]) := by
  have move := D.call_progress k ω st r (resulting r b)
  have same := D.derived_step f k ω st r b
  dsimp only [resulting]
  rw [same.1,same.2.1]
  refine ⟨move.sourced ok.sourced,move.seed.trans ok.original,?_,?_⟩
  · change (Syntax.step v.s r).state = _
    rw [ok.shadow]
    change (Syntax.step (Syntax.state (project st.1)) r).state = _
    rw [Syntax.next (D.publicInputs ω.1) k,D.call_state _ _ _ _ _ ok.sourced ok.original]
    rfl
  rw [step_log,ok.log,ok.shadow,record D k ω st r b ok.sourced ok.original]
  rfl

theorem fits_frames {qs : List (Query U)}
    (initial : Fits D ω.1 st.1.1 v qs)
    (part : frames (D.derived f).game k ω w j st a = pre ++ tail) :
    Fits D ω.1 (tip ((D.derived f).game.finish k ω w j st a) tail)
      (run v (pre.map Frame.request)).value (qs ++ pre.map Frame.log) := by
  induction pre generalizing st j a v qs with
  | nil =>
    rw [List.nil_append] at part
    rw [← part,tip_frames,List.map_nil,List.map_nil,List.append_nil]
    exact initial
  | cons p pre ih =>
    cases a with
    | stop => contradiction
    | ask r next =>
      rw [frames,List.cons_append] at part
      have rest := (List.cons.inj part).2
      obtain rfl := (List.cons.inj part).1
      have fitting := ih (initial.step f k r (w j)) rest
      rw [List.append_assoc,List.singleton_append] at fitting
      exact fitting

theorem fits_prefix (part : journal (D.derived f).game k ω w A = pre ++ tail) :
    Fits D ω.1 (point (D.derived f).game k ω w A tail)
      (run start (pre.map Frame.request)).value (pre.map Frame.log) :=
  fits_frames (st := ((D.derived f).game.init k ω).1) (j := 0)
    (a := A ((D.derived f).game.init k ω).2) (fits_start D ω.1) part

theorem raw_prefix (part : journal D.controller.source.game k ω w A = pre ++ tail) :
    Fits D ω.1 (point D.controller.source.game k ω w A tail)
      (run start (pre.map Frame.request)).value (pre.map Frame.log) := by
  rw [← D.original] at part ⊢
  exact fits_prefix part

theorem observes (D : Data U Ω P n) (f : Transform Ω n) (k : Nat)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (A : Game.Player U (Response U P n)) :
    let G := (D.derived f).game
    let v := (run start ((journal G k ω w A).map Frame.request)).value
    v.log = (G.run A k w ω).log ∧ v.dag = (G.run A k w ω).dag := by
  have ok := fits_prefix (D := D) (f := f) (k := k) (ω := ω) (w := w) (A := A)
    (List.append_nil _).symm
  exact ⟨ok.log.trans journal_log,ok.dag.trans ((D.derived f).game.finalState_graph ..)⟩

end Observe

end Proofs.BeeKEM.Security.Live.Agreement
