module

public import Proofs.BeeKEM.Security.Accounting
public import Mathlib.Probability.ProductMeasure

@[expose] public section

namespace Proofs.BeeKEM.Security.SingleChallenge

open MeasureTheory

variable {U Ω S R K : Type}

abbrev Coins (Ω K : Type) := Ω × (Nat → K)

section Randomness

variable [MeasurableSpace Ω] [MeasurableSpace K] (μ : Measure Ω) (ν : Measure K)
  [IsProbabilityMeasure ν]

noncomputable def law : Measure (Coins Ω K) :=
  μ.prod (Measure.infinitePi fun _ : Nat ↦ ν)

instance [IsProbabilityMeasure μ] : IsProbabilityMeasure (law μ ν) := by
  unfold law
  infer_instance

theorem law_cylinder (E : Set Ω) (is : Finset Nat) (F : Nat → Set K)
    (h : ∀ i ∈ is, MeasurableSet (F i)) :
    law μ ν (E ×ˢ Set.pi (↑is : Set Nat) F) = μ E * ∏ i ∈ is, ν (F i) := by
  rw [law, Measure.prod_prod, Measure.infinitePi_pi _ h]

end Randomness

structure Source (U Ω S R K : Type) where
  init : Nat → Ω → S × R
  graph : S → DAG
  ordinary : Nat → Ω → S → Request U → Answer S R
  challenge : Nat → Ω → S → U → Nat → Answer S (Option K)
  encode : Option K → R

structure Offer (S R : Type) where
  real : Answer S R
  ideal : R

def Offer.fake (a : Offer S R) : Answer S R := {a.real with reply := a.ideal}

def Offer.pick (a : Offer S R) : Option Bool → Answer S R
  | some false => a.fake
  | _ => a.real

inductive Route where
  | ordinary | real | ideal | external

def Route.cost : Route → Nat
  | .external => 1
  | _ => 0

def Offer.dispatch (a : Offer S R) (b : Bool) : Route → Answer S R
  | .ordinary | .real => a.real
  | .ideal => a.fake
  | .external => if b then a.real else a.fake

theorem Offer.record_dispatch (a : Offer S R) (b : Bool) (r : Request U) (m : Route) :
    r.record (a.dispatch b m) = r.record a.real := by
  cases m <;> cases b <;> cases r <;> rfl

inductive Program (U R : Type) where
  | stop (guess : Bool)
  | ask (req : Request U) (mode : Route) (next : R → Program U R)

def route (c i j : Nat) (r : Request U) : Route :=
  if r.cost = 0 then .ordinary
  else if j < c then
    if j < i then .ideal else if j = i then .external else .real
  else .ideal

def compile (c i j : Nat) : Strategy U R → Program U R
  | .stop b => .stop b
  | .ask r next => .ask r (route c i j r) (fun y ↦ compile c i (j + r.cost) (next y))

def Program.Within : Program U R → Nat → Prop
  | .stop _, _ => True
  | .ask _ m next, n => m.cost ≤ n ∧ ∀ y, (next y).Within (n - m.cost)

theorem route_cost (c i j : Nat) (r : Request U) :
    (route c i j r).cost = if r.cost ≠ 0 ∧ j = i ∧ i < c then 1 else 0 := by
  unfold route
  split_ifs <;> simp only [Route.cost] <;> omega

theorem compile_within (c i j n : Nat) (a : Strategy U R)
    (h : j ≤ i → i < c → 1 ≤ n) : (compile c i j a).Within n := by
  induction a generalizing j n with
  | stop => trivial
  | ask r next ih =>
    rw [compile, Program.Within]
    rw [route_cost]
    constructor
    · split <;> omega
    · intro y
      apply ih
      split <;> omega

theorem at_most_one (c i : Nat) (a : Strategy U R) : (compile c i 0 a).Within 1 :=
  compile_within _ _ _ _ _ (by intros; omega)

def world (c i : Nat) (b : Bool) (j : Nat) : Bool :=
  if j < c then (if j < i then false else if j = i then b else true) else false

theorem dispatch_route (a : Offer S R) (b : Bool) (c i j : Nat) (r : Request U) :
    a.dispatch b (route c i j r) =
      a.pick (if r.cost = 0 then none else some (world c i b j)) := by
  unfold route world
  split_ifs <;> cases b <;> rfl

structure Result (U : Type) where
  trace : Transcript U
  forwarded : List (Query U)

def Result.record (z : Result U) (r : Request U) (m : Route) (a : Answer S R) : Result U :=
  ⟨z.trace.record r a, if m.cost = 0 then z.forwarded else r.record a :: z.forwarded⟩

def selected (c i j : Nat) (qs : List (Query U)) : List (Query U) :=
  if j ≤ i ∧ i < c then ((qs.filter Query.isChallenge)[i-j]?).toList else []

theorem selected_cons (c i j : Nat) (r : Request U) (a : Answer S R) (qs : List (Query U)) :
    selected c i j (r.record a :: qs) =
      if (route c i j r).cost = 0 then selected c i (j + r.cost) qs
      else r.record a :: selected c i (j + r.cost) qs := by
  have hc : (r.record a).isChallenge = decide (r.cost ≠ 0) := by cases r <;> rfl
  rw [route_cost]
  unfold selected
  rw [List.filter_cons, hc]
  by_cases hz : r.cost = 0
  · simp [hz]
  have one : r.cost = 1 := by cases r <;> simp_all [Request.cost]
  rw [one]
  by_cases hi : i < c
  · rcases lt_trichotomy j i with h | rfl | h
    · have idx : i - j = i - (j + 1) + 1 := by omega
      simp [hi, h.le, h.ne, Nat.succ_le_of_lt h, idx]
    · simp [hi]
    · simp [hi, h.ne', h.not_ge, show ¬ j + 1 ≤ i by omega]
  · simp [hi]

namespace Source

variable (D : Source U Ω S R K)

def prepare (κ : Nat) (ω : Ω) (st : S) (z : K) : Request U → Offer S R
  | .challenge x n =>
    let a := D.challenge κ ω st x n
    ⟨⟨a.state, D.encode a.reply, a.op, a.seen, a.autoWin⟩,
      D.encode (a.reply.map fun _ ↦ z)⟩
  | r =>
    let a := D.ordinary κ ω st r
    ⟨a, a.reply⟩

def offer (κ : Nat) (ω : Coins Ω K) (st : S × Nat) (r : Request U) : Offer (S × Nat) R :=
  let a := D.prepare κ ω.1 st.1 (ω.2 st.2) r
  ⟨⟨(a.real.state, st.2 + r.cost), a.real.reply, a.real.op, a.real.seen, a.real.autoWin⟩,
    a.ideal⟩

def game : Game U (Coins Ω K) (S × Nat) R where
  init κ ω := let start := D.init κ ω.1; ((start.1, 0), start.2)
  graph st := D.graph st.1
  call κ ω st r bit := (D.offer κ ω st r).pick bit

theorem advance (κ : Nat) (ω : Coins Ω K) (st : S × Nat) (r : Request U) (bit : Option Bool) :
    (D.game.call κ ω st r bit).state.2 = st.2 + r.cost := by
  rcases bit with _ | (_ | _) <;> rfl

def execute (κ : Nat) (ω : Coins Ω K) (b : Bool) (st : S × Nat) : Program U R → Result U
  | .stop guess => ⟨⟨D.graph st.1, [], guess, false⟩, []⟩
  | .ask r mode next =>
    let a := (D.offer κ ω st r).dispatch b mode
    (execute κ ω b a.state (next a.reply)).record r mode a

theorem execute_within (κ : Nat) (ω : Coins Ω K) (b : Bool) (st : S × Nat)
    {p : Program U R} {n : Nat} (h : p.Within n) :
    (D.execute κ ω b st p).forwarded.length ≤ n := by
  induction p generalizing st n with
  | stop => exact Nat.zero_le _
  | ask r m next ih =>
    rw [Program.Within] at h
    let a := (D.offer κ ω st r).dispatch b m
    have le := ih a.reply a.state (h.2 a.reply)
    change (if m.cost = 0 then (D.execute κ ω b a.state (next a.reply)).forwarded
      else r.record a :: (D.execute κ ω b a.state (next a.reply)).forwarded).length ≤ n
    split
    · omega
    · rw [List.length_cons]
      omega

theorem execute_blind (κ : Nat) (ω : Coins Ω K) (b b' : Bool) (st : S × Nat)
    {p : Program U R} (h : p.Within 1) :
    (D.execute κ ω b st p).forwarded = (D.execute κ ω b' st p).forwarded := by
  induction p generalizing st with
  | stop => rfl
  | ask r m next ih =>
    rw [Program.Within] at h
    by_cases hm : m.cost = 0
    · have same : (D.offer κ ω st r).dispatch b m = (D.offer κ ω st r).dispatch b' m := by
        cases m <;> first | rfl | contradiction
      simp only [execute, Result.record, same, hm, ite_true]
      apply ih
      simpa only [hm, Nat.sub_zero] using h.2 _
    · have empty (d : Bool) (s : S × Nat) (y : R) :
          (D.execute κ ω d s (next y)).forwarded = [] := by
        have le := D.execute_within κ ω d s (h.2 y)
        exact List.length_eq_zero_iff.mp (by omega)
      simp only [execute, Result.record, hm, ite_false, empty, Offer.record_dispatch]

def run (A : Game.Player U R) (c κ i : Nat) (b : Bool) (ω : Coins Ω K) : Result U :=
  let start := D.init κ ω.1
  D.execute κ ω b (start.1, 0) (compile c i 0 (A start.2))

theorem execute_compile (c κ i : Nat) (ω : Coins Ω K) (b : Bool) (st : S × Nat)
    (a : Strategy U R) :
    let z := D.execute κ ω b st (compile c i st.2 a)
    z.trace = D.game.execute κ ω (world c i b) st.2 st a ∧
      z.forwarded = selected c i st.2 z.trace.log := by
  induction a generalizing st with
  | stop =>
    refine ⟨rfl, ?_⟩
    simp [execute, compile, selected]
  | ask r next ih =>
    let bit := if r.cost = 0 then none else some (world c i b st.2)
    let ans := D.game.call κ ω st r bit
    have head : (D.offer κ ω st r).dispatch b (route c i st.2 r) = ans :=
      dispatch_route _ _ _ _ _ _
    have adv : ans.state.2 = st.2 + r.cost := D.advance _ _ _ _ _
    have tail := ih ans.reply ans.state
    dsimp only at tail
    rw [adv] at tail
    dsimp only [compile, execute, Game.execute]
    rw [head]
    refine ⟨congrArg (fun t : Transcript U ↦ t.record r ans) tail.1, ?_⟩
    simp only [Result.record, Transcript.record, selected_cons, tail.2]

theorem run_eq (A : Game.Player U R) (c κ i : Nat) (b : Bool) (ω : Coins Ω K) :
    (D.run A c κ i b ω).trace = D.game.run A κ (world c i b) ω :=
  (D.execute_compile c κ i ω b ((D.init κ ω.1).1, 0) (A (D.init κ ω.1).2)).1

theorem replay (A : Game.Player U R) (c κ i : Nat) (b : Bool) (ω : Coins Ω K) :
    let t := (D.run A c κ i b ω).trace
    let u := D.game.run A κ (world c i b) ω
    t.log = u.log ∧ (BeePred t.dag κ t.log ↔ BeePred u.dag κ u.log) ∧
      challengeCount t.log = challengeCount u.log ∧ addCount t.log = addCount u.log := by
  simp only [run_eq, iff_self, and_self]

theorem forwarded_eq (A : Game.Player U R) (c κ i : Nat) (b : Bool) (ω : Coins Ω K) :
    let z := D.run A c κ i b ω
    z.forwarded = if i < c then ((z.trace.log.filter Query.isChallenge)[i]?).toList else [] := by
  have h := (D.execute_compile c κ i ω b ((D.init κ ω.1).1, 0) (A (D.init κ ω.1).2)).2
  simpa only [run, selected, Nat.zero_le, true_and, Nat.sub_zero] using h

theorem forwarded_le_one (A : Game.Player U R) (c κ i : Nat) (b : Bool) (ω : Coins Ω K) :
    (D.run A c κ i b ω).forwarded.length ≤ 1 := by
  rw [forwarded_eq]
  split
  · exact Option.length_toList_le
  · exact Nat.zero_le _

theorem forwarded_independent (A : Game.Player U R) (c κ i : Nat) (b b' : Bool) (ω : Coins Ω K) :
    (D.run A c κ i b ω).forwarded = (D.run A c κ i b' ω).forwarded :=
  D.execute_blind κ ω b b' _ (at_most_one c i _)

theorem no_call {A : Game.Player U R} {c κ i : Nat} {b : Bool} {ω : Coins Ω K}
    (h : (D.run A c κ i b ω).forwarded = []) (b' : Bool) :
    (D.run A c κ i b ω).trace = (D.run A c κ i b' ω).trace := by
  rw [forwarded_eq, run_eq] at h
  rw [run_eq, run_eq]
  apply Game.execute_congr
  intro j _ hj
  by_cases hi : i < c
  · rw [ite_eq_left hi, Option.toList_eq_nil_iff, List.getElem?_eq_none_iff] at h
    have lt : j < i := by
      apply lt_of_lt_of_le _ h
      simpa only [Game.run, challengeCount, List.countP_eq_length_filter, Nat.zero_add] using hj
    simp [world, lt]
  · unfold world
    split
    · rw [ite_eq_left (show j < i by omega), ite_eq_left (show j < i by omega)]
    · rfl

section Probability

variable [MeasurableSpace Ω] [MeasurableSpace K] (μ : Measure (Coins Ω K))

noncomputable def output (A : Game.Player U R) (c κ i : Nat) (b : Bool) : ℝ :=
  μ.real {ω | Game.Accept κ true (D.run A c κ i b ω).trace}

theorem output_eq_single (A : Game.Player U R) (c κ i : Nat) (b : Bool) :
    D.output μ A c κ i b = Hybrid.single (D.game.cutOutput μ A c κ) i b := by
  unfold output Hybrid.single Game.cutOutput Game.outputProb
  simp_rw [D.run_eq]
  rfl

theorem simulates (A : Game.Player U R) (c κ i : Nat) :
    Hybrid.Simulates (D.output μ A c κ) i (Hybrid.mixed (D.game.cutOutput μ A c κ) i)
      (Hybrid.mixed (D.game.cutOutput μ A c κ) (i+1)) := by
  refine ⟨true, false, ?_, ?_⟩
  · exact (D.output_eq_single μ A c κ i true).trans (Hybrid.single_true _ _)
  · exact (D.output_eq_single μ A c κ i false).trans (Hybrid.single_false _ _)

variable {μ} {D} {A : Game.Player U R} {c n κ : Nat}

theorem many_to_single (budget : D.game.Budget A c n) (hk : 1 ≤ κ) :
    ∃ i, (0 < c → i < c) ∧
      |D.game.outputProb μ A κ true (fun _ ↦ true) -
        D.game.outputProb μ A κ true (fun _ ↦ false)| ≤
          (c : ℝ) * Hybrid.gap (D.output μ A c κ) i := by
  obtain ⟨i, hi, h⟩ := Hybrid.many_to_single
    (Game.cut_limited (G := D.game) (μ := μ) (A := A) (c := c) (κ := κ))
  rw [Game.cut_constant budget hk, Game.cut_constant budget hk false] at h
  refine ⟨i, hi, ?_⟩
  simpa only [Hybrid.gap, output_eq_single] using h

theorem simulations_iff {B C : Type*} {L : Nat} {H : B → Bool → ℝ} {E : C → Bool → ℝ}
    {bs : Finset B} {cs : Finset C} :
    D.game.Simulations μ A c L H E bs cs ↔
      ∀ k, 1 ≤ k → ∀ i < c, ∃ h ≤ Nat.clog 2 (L+1),
        Hybrid.SinglePath H E bs cs h (D.output μ A c k i true) (D.output μ A c k i false) := by
  simp only [Game.Simulations, output_eq_single]

end Probability
end Source
end Proofs.BeeKEM.Security.SingleChallenge
