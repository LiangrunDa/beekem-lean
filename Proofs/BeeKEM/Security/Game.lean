module

public import Proofs.BeeKEM.Security.Predicate
public import Proofs.BeeKEM.Security.Hybrid
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory

variable {U Ω R S : Type}

inductive Request (U : Type) where
  | create (author : U) (others : List U)
  | add (author target : U)
  | remove (author target : U)
  | update (author : U)
  | challenge (id : U) (ctr : Nat)
  | compromise (id : U)
  | reveal (id : U) (ctr : Nat)
  | deliver (id : U) (ctr : Nat) (recipient : U)

structure Answer (S R : Type) where
  state : S
  reply : R
  op : Nat
  seen : View
  autoWin : Bool

def Request.record (a : Answer S R) : Request U → Query U
  | .create u _ => .create u a.op
  | .add u x => .add u x a.op
  | .remove u x => .remove u x a.op
  | .update u => .update u a.op
  | .challenge x n => .challenge x n a.op
  | .compromise x => .compromise x a.seen
  | .reveal x n => .reveal x n
  | .deliver x n y => .deliver x n y

def Request.cost : Request U → Nat
  | .challenge .. => 1
  | _ => 0

inductive Strategy (U R : Type) where
  | stop (guess : Bool)
  | ask (req : Request U) (next : R → Strategy U R)

structure Transcript (U : Type) where
  dag : DAG
  log : List (Query U)
  guess : Bool
  autoWin : Bool

def Transcript.record (t : Transcript U) (r : Request U) (a : Answer S R) : Transcript U :=
  {t with log := r.record a :: t.log, autoWin := a.autoWin || t.autoWin}

theorem Transcript.count (t : Transcript U) (r : Request U) (a : Answer S R) :
    challengeCount (t.record r a).log = r.cost + challengeCount t.log := by
  cases r <;> simp [challengeCount, record, Request.record, Query.isChallenge, Request.cost,
    List.countP_cons, Nat.add_comm]

structure Game (U Ω S R : Type) where
  init : Nat → Ω → S × R
  graph : S → DAG
  call : Nat → Ω → S → Request U → Option Bool → Answer S R

namespace Game

variable (G : Game U Ω S R)

def execute (κ : Nat) (ω : Ω) (w : Nat → Bool) (j : Nat) (st : S) :
    Strategy U R → Transcript U
  | .stop b => ⟨G.graph st, [], b, false⟩
  | .ask r next =>
    let a := G.call κ ω st r (if r.cost = 0 then none else some (w j))
    (execute κ ω w (j + r.cost) a.state (next a.reply)).record r a

abbrev Player (U R : Type) := R → Strategy U R

def run (A : Player U R) (κ : Nat) (w : Nat → Bool) (ω : Ω) : Transcript U :=
  let start := G.init κ ω
  G.execute κ ω w 0 start.1 (A start.2)

def Budget (A : Player U R) (c n : Nat) : Prop :=
  ∀ κ, 1 ≤ κ → ∀ b ω,
    let qs := (G.run A κ (fun _ ↦ b) ω).log
    challengeCount qs ≤ c ∧ addCount qs ≤ n

theorem execute_congr (κ : Nat) (ω : Ω) (w v : Nat → Bool) (j : Nat) (st : S)
    (a : Strategy U R)
    (h : ∀ i, j ≤ i → i < j + challengeCount (G.execute κ ω w j st a).log → w i = v i) :
    G.execute κ ω w j st a = G.execute κ ω v j st a := by
  induction a generalizing j st with
  | stop => rfl
  | ask r next ih =>
    simp only [execute, Transcript.count] at h ⊢
    have e : (if r.cost = 0 then none else some (w j)) =
        (if r.cost = 0 then none else some (v j)) := by
      split
      · rfl
      · rw [h j le_rfl (by omega)]
    rw [← e]
    congr 1
    apply ih
    intro i hi hlt
    exact h i (by omega) (by omega)

def HybridBudget (A : Player U R) (κ c : Nat) : Prop :=
  ∀ w ω, challengeCount (G.run A κ w ω).log ≤ c

theorem run_congr {A : Player U R} {κ c : Nat} (h : G.HybridBudget A κ c)
    {w v : Nat → Bool} (hw : ∀ i < c, w i = v i) (ω : Ω) :
    G.run A κ w ω = G.run A κ v ω := by
  apply execute_congr
  intro i _ hi
  exact hw i (lt_of_lt_of_le (by simpa [run] using hi) (h w ω))

def Wins (κ : Nat) (b : Bool) (t : Transcript U) : Prop :=
  BeePred t.dag κ t.log ∧ (t.autoWin = true ∨ t.guess = b)

def Accept (κ : Nat) (b : Bool) (t : Transcript U) : Prop :=
  BeePred t.dag κ t.log ∧ t.guess = b

variable [MeasurableSpace Ω] (μ : Measure Ω)

noncomputable def success (A : Player U R) (κ : Nat) (b : Bool) : ℝ :=
  μ.real {ω | Wins κ b (G.run A κ (fun _ ↦ b) ω)}

noncomputable def advantage (A : Player U R) (κ : Nat) : ℝ :=
  (G.success μ A κ true + G.success μ A κ false) / 2

noncomputable def outputProb (A : Player U R) (κ : Nat) (b : Bool) (w : Nat → Bool) : ℝ :=
  μ.real {ω | Accept κ b (G.run A κ w ω)}

theorem limited {A : Player U R} {κ c : Nat} (h : G.HybridBudget A κ c) (b : Bool) :
    Hybrid.Limited (G.outputProb μ A κ b) c := by
  intro w v hw
  unfold outputProb
  simp_rw [G.run_congr h hw]

end Game
end Proofs.BeeKEM.Security
