module

public import Proofs.BeeKEM.Security.IdealSecret
public import Proofs.BeeKEM.Security.Family

@[expose] public section

namespace Proofs.BeeKEM.Security

open MeasureTheory SingleChallenge

namespace Game

variable {U Ω S R : Type} (G : Game U Ω S R)

def finish (κ : Nat) (ω : Ω) (w : Nat → Bool) (j : Nat) (st : S) : Strategy U R → S
  | .stop _ => st
  | .ask r next =>
    let a := G.call κ ω st r (if r.cost = 0 then none else some (w j))
    finish κ ω w (j + r.cost) a.state (next a.reply)

def finalState (A : Player U R) (κ : Nat) (w : Nat → Bool) (ω : Ω) : S :=
  let start := G.init κ ω
  G.finish κ ω w 0 start.1 (A start.2)

theorem finish_graph (κ : Nat) (ω : Ω) (w : Nat → Bool) (j : Nat) (st : S)
    (a : Strategy U R) :
    G.graph (G.finish κ ω w j st a) = (G.execute κ ω w j st a).dag := by
  induction a generalizing j st with
  | stop => rfl
  | ask r next ih =>
    dsimp only [finish, execute, Transcript.record]
    exact ih _ _ _

theorem finalState_graph (A : Player U R) (κ : Nat) (w : Nat → Bool) (ω : Ω) :
    G.graph (G.finalState A κ w ω) = (G.run A κ w ω).dag :=
  G.finish_graph _ _ _ _ _ _

end Game

namespace IdealSecret

variable {Ω K : Type} [MeasurableSpace Ω] [MeasurableSpace K]
  [Countable Ω] [Countable K] [MeasurableSingletonClass Ω] [MeasurableSingletonClass K]

theorem measurableSet_of_prefix {E : Set (Coins Ω K)}
    (h : ∀ x ∈ E, ∃ j, ∀ y, Before j x y → y ∈ E) : MeasurableSet E := by
  let code (j : Nat) (x : Coins Ω K) := (x.1, initial j x)
  have measurable (j : Nat) : Measurable (code j) :=
    measurable_fst.prodMk (measurable_initial j)
  let good (j : Nat) := {p | ∀ x, code j x = p → x ∈ E}
  have eq : E = ⋃ j, code j ⁻¹' good j := by
    ext x
    rw [Set.mem_iUnion]
    constructor
    · intro hx
      obtain ⟨j, stable⟩ := h x hx
      refine ⟨j, fun y hy ↦ stable y ⟨(congrArg Prod.fst hy).symm, ?_⟩⟩
      intro i hi
      exact congrFun (congrArg Prod.snd hy.symm) ⟨i, hi⟩
    · rintro ⟨j, hj⟩
      exact hj x rfl
  rw [eq]
  exact MeasurableSet.iUnion fun j ↦ (Set.to_countable (good j)).measurableSet.preimage (measurable j)

theorem Past.measurableSet {E : Set (Coins Ω K)} {j : Nat} (past : Past j E) :
    MeasurableSet E :=
  measurableSet_of_prefix fun x hx ↦ ⟨j, fun y hy ↦ (past x y hy).mp hx⟩

end IdealSecret

namespace SingleChallenge.Source

open IdealSecret

variable {U Ω S R K : Type} (D : Source U Ω S R K)

theorem finish_count (κ : Nat) (ω : Coins Ω K) (w : Nat → Bool) (j : Nat) (st : S × Nat)
    (a : Strategy U R) :
    (D.game.finish κ ω w j st a).2 =
      st.2 + challengeCount (D.game.execute κ ω w j st a).log := by
  induction a generalizing j st with
  | stop => rfl
  | ask r next ih =>
    dsimp only [Game.finish, Game.execute]
    rw [ih, Transcript.count, D.advance, Nat.add_assoc]

theorem finalState_count (A : Game.Player U R) (κ : Nat) (w : Nat → Bool) (ω : Coins Ω K) :
    (D.game.finalState A κ w ω).2 = challengeCount (D.game.run A κ w ω).log := by
  unfold Game.finalState Game.run
  rw [D.finish_count, show (D.game.init κ ω).1.2 = 0 from rfl, Nat.zero_add]

theorem execute_prefix (κ : Nat) (w : Nat → Bool) (j : Nat) (st : S × Nat)
    (a : Strategy U R) {x y : Coins Ω K} {m : Nat} (h : Before m x y)
    (enough : st.2 + challengeCount (D.game.execute κ x w j st a).log ≤ m) :
    D.game.execute κ x w j st a = D.game.execute κ y w j st a ∧
      D.game.finish κ x w j st a = D.game.finish κ y w j st a := by
  induction a generalizing j st with
  | stop => exact ⟨rfl, rfl⟩
  | ask r next ih =>
    dsimp only [Game.execute] at enough
    rw [Transcript.count] at enough
    let bit := if r.cost = 0 then none else some (w j)
    let ans := D.game.call κ x st r bit
    have first := call_before D κ st r bit h (by omega)
    have lt : ans.state.2 +
        challengeCount (D.game.execute κ x w (j + r.cost) ans.state (next ans.reply)).log ≤ m := by
      rw [show ans.state.2 = st.2 + r.cost from D.advance κ x st r bit, Nat.add_assoc]
      exact enough
    have tail := ih ans.reply (j + r.cost) ans.state lt
    dsimp only [Game.execute, Game.finish]
    rw [← first]
    exact ⟨congrArg (fun t : Transcript U ↦ t.record r ans) tail.1, tail.2⟩

theorem run_prefix (A : Game.Player U R) (κ : Nat) (w : Nat → Bool) {x y : Coins Ω K}
    (h : Before (challengeCount (D.game.run A κ w x).log) x y) :
    D.game.run A κ w x = D.game.run A κ w y ∧
      D.game.finalState A κ w x = D.game.finalState A κ w y := by
  have eq : D.game.init κ x = D.game.init κ y := by simp only [game, h.1]
  dsimp only [Game.run, Game.finalState]
  rw [← eq]
  apply D.execute_prefix _ _ _ _ _ h
  rw [show (D.game.init κ x).1.2 = 0 from rfl, Nat.zero_add]
  exact le_rfl

variable [MeasurableSpace Ω] [MeasurableSpace K] [Countable Ω] [Countable K]
  [MeasurableSingletonClass Ω] [MeasurableSingletonClass K]

theorem measurable_execute (κ : Nat) (w : Nat → Bool) (j : Nat) (st : S × Nat)
    (a : Strategy U R) (P : Transcript U → S × Nat → Prop) :
    MeasurableSet {ω | P (D.game.execute κ ω w j st a) (D.game.finish κ ω w j st a)} := by
  apply measurableSet_of_prefix
  intro x hx
  refine ⟨st.2 + challengeCount (D.game.execute κ x w j st a).log, ?_⟩
  intro y hy
  have h := D.execute_prefix κ w j st a hy le_rfl
  simpa only [Set.mem_ofPred_eq, h.1, h.2] using hx

theorem measurable_finish (κ : Nat) (w : Nat → Bool) (j : Nat) (st : S × Nat)
    (a : Strategy U R) (P : S × Nat → Prop) :
    MeasurableSet {ω | P (D.game.finish κ ω w j st a)} :=
  D.measurable_execute κ w j st a (fun _ ↦ P)

theorem measurable_joint (A : Game.Player U R) (κ : Nat) (w : Nat → Bool)
    (P : Transcript U → S × Nat → Prop) :
    MeasurableSet {ω | P (D.game.run A κ w ω) (D.game.finalState A κ w ω)} := by
  apply measurableSet_of_prefix
  intro x hx
  refine ⟨challengeCount (D.game.run A κ w x).log, ?_⟩
  intro y hy
  have h := D.run_prefix A κ w hy
  simpa only [Set.mem_ofPred_eq, h.1, h.2] using hx

theorem measurable_finalState (A : Game.Player U R) (κ : Nat) (w : Nat → Bool)
    (P : S × Nat → Prop) :
    MeasurableSet {ω | P (D.game.finalState A κ w ω)} :=
  D.measurable_joint A κ w (fun _ ↦ P)

theorem measurable_run (A : Game.Player U R) (κ : Nat) (w : Nat → Bool) (P : Transcript U → Prop) :
    MeasurableSet {ω | P (D.game.run A κ w ω)} :=
  D.measurable_joint A κ w (fun t _ ↦ P t)

theorem measurable_accept (A : Game.Player U R) (κ : Nat) (w : Nat → Bool) (b : Bool) :
    MeasurableSet {ω | Game.Accept κ b (D.game.run A κ w ω)} :=
  D.measurable_run A κ w (Game.Accept κ b)

theorem measurable_wins (A : Game.Player U R) (κ : Nat) (w : Nat → Bool) (b : Bool) :
    MeasurableSet {ω | Game.Wins κ b (D.game.run A κ w ω)} :=
  D.measurable_run A κ w (Game.Wins κ b)

theorem measurable_safe (A : Game.Player U R) (κ : Nat) (w : Nat → Bool) :
    MeasurableSet {ω | let t := D.game.run A κ w ω; BeePred t.dag κ t.log} :=
  D.measurable_run A κ w (fun t ↦ BeePred t.dag κ t.log)

theorem measurable_compiled (A : Game.Player U R) (c κ i : Nat) (b : Bool) (P : Result U → Prop) :
    MeasurableSet {ω | P (D.run A c κ i b ω)} := by
  let observe (t : Transcript U) : Result U :=
    ⟨t, if i < c then ((t.log.filter Query.isChallenge)[i]?).toList else []⟩
  have eq (ω : Coins Ω K) :
      D.run A c κ i b ω = observe (D.game.run A κ (world c i b) ω) := by
    rw [← D.run_eq]
    unfold observe
    rw [← D.forwarded_eq]
  simp_rw [eq]
  exact D.measurable_run A κ _ fun t ↦ P (observe t)

end SingleChallenge.Source

namespace Family

variable {U : Type} {Ω K S R : Nat → Type}
  [∀ z, MeasurableSpace (Ω z)] [∀ z, MeasurableSpace (K z)]
  (D : ∀ z, Source U (Ω z) (S z) (R z) (K z))
  (μ : ∀ z, Measure (Ω z)) (ν : ∀ z, Measure (K z))
  [∀ z, IsProbabilityMeasure (μ z)] [∀ z, IsProbabilityMeasure (ν z)]

noncomputable def ofSource :
    Family U (fun z ↦ Coins (Ω z) (K z)) (fun z ↦ S z × Nat) R where
  game z := (D z).game
  law z := SingleChallenge.law (μ z) (ν z)
  prob z := by infer_instance

theorem observable_ofSource [∀ z, Countable (Ω z)] [∀ z, Countable (K z)]
    [∀ z, MeasurableSingletonClass (Ω z)] [∀ z, MeasurableSingletonClass (K z)]
    (A : Players U R) : (ofSource D μ ν).Observable A :=
  fun z k _ b ↦ (D z).measurable_accept (A z) k (fun _ ↦ b) true

end Family

theorem IdealSecret.target_joint_countable {U Ω S R : Type} {n : Nat}
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω)
    (D : Source U Ω S R (IdealSecret.Bits n)) (A : Game.Player U R)
    (κ j : Nat) (w : Nat → Bool) (test : Option (Query U) → Prop) (z : IdealSecret.Bits n) :
    let E := {ω | test (IdealSecret.target j (D.game.run A κ w ω))}
    law μ (IdealSecret.uniform n) (E ∩ {ω | ω.2 j = z}) =
      law μ (IdealSecret.uniform n) E * (1 / 2 ^ n) :=
  IdealSecret.target_joint μ D A κ j w test (IdealSecret.target_past D A κ j w test).measurableSet z

end Proofs.BeeKEM.Security
