module

public import Proofs.BeeKEM.Security.CostOnline
public import Proofs.BeeKEM.Security.CostPredicate
public import Proofs.BeeKEM.Security.GuessLaw

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost

open SingleChallenge IdealSecret MeasureTheory

variable {U Ω S R K : Type} {q v k c m i j u n : Nat}

def cutLog (i : Nat) : List (Query U) → Tick (List (Query U) × Option (Query U))
  | [] => ⟨([], none), 1⟩
  | a :: rest =>
    if a.isChallenge && i == 0 then ⟨([], some a), 4⟩
    else
      let tail := cutLog (if a.isChallenge then i - 1 else i) rest
      ⟨(a :: tail.value.1, tail.value.2), tail.steps + 7⟩

theorem cutLog_value (i : Nat) (qs : List (Query U)) :
    (cutLog i qs).value = (history i qs, (qs.filter Query.isChallenge)[i]?) := by
  induction qs generalizing i with
  | nil => simp [cutLog, history]
  | cons a rest ih =>
    cases h : a.isChallenge <;> cases i <;> simp [cutLog, history, ih, h]

theorem cutLog_steps (i : Nat) (qs : List (Query U)) :
    (cutLog i qs).steps ≤ 7 * qs.length + 1 := by
  induction qs generalizing i with
  | nil => simp [cutLog]
  | cons a rest ih =>
    rw [cutLog, List.length_cons]
    split
    · exact (show 4 ≤ 7 * (rest.length + 1) + 1 from by omega)
    · exact (Nat.add_le_add_right (ih _) 7).trans (by omega)

def ids (qs : List (Query U)) : Tick (List Nat) :=
  collect (fun
    | .update _ e => ⟨some e, 1⟩
    | _ => ⟨none, 1⟩) qs

@[simp] theorem ids_value (qs : List (Query U)) :
    (ids qs).value = Game.updateIds qs := by
  rw [ids, collect_value, Game.updateIds]
  congr 1
  funext a
  cases a <;> rfl

theorem ids_steps {qs : List (Query U)} (len : qs.length ≤ q) :
    (ids qs).steps ≤ scanBound q 1 := by
  apply collect_steps len
  intro a _
  cases a <;> exact le_refl _

def firstIndex (e : Nat) : List Nat → Tick (Option Nat)
  | [] => ⟨none, 1⟩
  | a :: rest =>
    if a = e then ⟨some 0, 2⟩
    else
      let tail := firstIndex e rest
      ⟨tail.value.map Nat.succ, tail.steps + 4⟩

theorem firstIndex_value (e : Nat) (xs : List Nat) :
    (firstIndex e xs).value = if e ∈ xs then some (xs.idxOf e) else none := by
  induction xs with
  | nil => simp [firstIndex]
  | cons a rest ih =>
    by_cases h : a = e
    · simp [firstIndex, h]
    · by_cases he : e ∈ rest <;>
        simp [firstIndex, h, Ne.symm h, List.idxOf_cons_ne _ h, ih, he]

theorem firstIndex_steps (e : Nat) (xs : List Nat) :
    (firstIndex e xs).steps ≤ 4 * xs.length + 1 := by
  induction xs with
  | nil => simp [firstIndex]
  | cons a rest ih =>
    rw [firstIndex, List.length_cons]
    split
    · exact (show 2 ≤ 4 * (rest.length + 1) + 1 from by omega)
    · exact (Nat.add_le_add_right ih 4).trans (by omega)

def readTarget (ys : List Nat) : Option (Query U) → Tick (Option Nat)
  | some (.challenge _ _ e) => firstIndex e ys
  | _ => ⟨none, 1⟩

def label (i : Nat) (t : Transcript U) : Tick (Option Nat) :=
  let pre := cutLog i t.log
  let ys := ids pre.value.1
  let hit := readTarget ys.value pre.value.2
  ⟨hit.value, pre.steps + ys.steps + hit.steps + 1⟩

theorem label_value (i : Nat) (t : Transcript U) : (label i t).value = UpdateGuess.label i t := by
  simp only [label, cutLog_value, ids_value, UpdateGuess.label, target]
  cases (t.log.filter Query.isChallenge)[i]? with
  | none => rfl
  | some a => cases a <;> first | rfl | exact firstIndex_value _ _

def labelBound (q : Nat) := 13 * q + 4

theorem label_steps {t : Transcript U} (len : t.log.length ≤ q) :
    (label i t).steps ≤ labelBound q := by
  have hl := (history_prefix i t.log).length_le.trans len
  have h1 := cutLog_steps i t.log
  have h2 := ids_steps hl
  have h3 : (Game.updateIds (history i t.log)).length ≤ q :=
    (List.length_filterMap_le _ _).trans hl
  have h4 (a : Option (Query U)) : (readTarget (Game.updateIds (history i t.log)) a).steps ≤
      4 * q + 1 := by
    cases a with
    | none => exact Nat.succ_le_succ (Nat.zero_le _)
    | some a =>
      cases a <;> try exact Nat.succ_le_succ (Nat.zero_le _)
      exact (firstIndex_steps _ _).trans (by omega)
  simp only [label, cutLog_value, ids_value]
  exact (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add h1 h2) (h4 _)) 1).trans
    (by unfold scanBound labelBound; omega)

def CompromiseBound (D : Source U Ω S R K) (k v : Nat) : Prop :=
  ∀ ω st x, (D.ordinary k ω st (.compromise x)).seen.card ≤ v

theorem execute_views {D : Source U Ω S R K} (hv : CompromiseBound D k v)
    (ω : Coins Ω K) (w : Nat → Bool) (i : Nat) (st : S × Nat) (a : Strategy U R) :
    ViewBound (D.game.execute k ω w i st a).log v := by
  induction a generalizing i st with
  | stop => simp [ViewBound, Game.execute]
  | ask r next ih =>
    intro x s hs
    simp only [Game.execute, Transcript.record, List.mem_cons] at hs
    rcases hs with eq | mem
    · cases r <;> simp [Request.record] at eq
      obtain ⟨rfl, rfl⟩ := eq
      exact hv _ _ _
    · exact ih _ _ _ _ _ mem

theorem run_views {D : Source U Ω S R K} (hv : CompromiseBound D k v)
    (A : Game.Player U R) (c i : Nat) (b : Bool) (ω : Coins Ω K) :
    ViewBound (D.run A c k i b ω).trace.log v := by
  rw [D.run_eq]
  exact execute_views hv _ _ _ _ _

variable [DecidableEq U]

def accept (k : Nat) (t : Transcript U) : Tick Bool :=
  (check t.dag k t.log).both ⟨t.guess, 1⟩

theorem accept_iff (k : Nat) (t : Transcript U) :
    (accept k t).value = true ↔ Game.Accept k true t := by
  simp [accept, check_iff, Game.Accept]

theorem accept_steps {t : Transcript U} (len : t.log.length ≤ q)
    (views : ViewBound t.log v) : (accept k t).steps ≤ checkBound q v + 2 :=
  Nat.add_le_add_right (Nat.add_le_add_right (check_steps len views) 1) 1

def observe (k i j : Nat) (t : Transcript U) : Tick Bool :=
  (accept k t).both ((label i t).map fun idx ↦ decide (idx = some j))

theorem observe_iff (k i j : Nat) (t : Transcript U) :
    (observe k i j t).value = true ↔ UpdateGuess.Observe k i j t := by
  simp [observe, Tick.map, accept_iff, label_value, UpdateGuess.Observe]

def observeBound (q v : Nat) := checkBound q v + labelBound q + 4

theorem observe_steps {t : Transcript U} (len : t.log.length ≤ q)
    (views : ViewBound t.log v) : (observe k i j t).steps ≤ observeBound q v :=
  (Nat.add_le_add_right (Nat.add_le_add (accept_steps len views)
    (Nat.add_le_add_right (label_steps len) 1)) 1).trans_eq (by unfold observeBound; omega)

theorem observe_poly {q v : Nat → Nat} (hq : PolyBound q) (hv : PolyBound v) :
    PolyBound (fun z ↦ observeBound (q z) (v z)) :=
  let lab := ((PolyBound.const 13).mul hq).add (PolyBound.const 4)
  ((check_poly hq hv).add lab).add (PolyBound.const 4)

variable (f : Fees) (D : Source U Ω S R K) (A : Game.Player U R)

def guess (c m k : Nat) (b : Bool) (z : (Nat × Nat) × Coins Ω K) : Tick Bool :=
  let start := f .draw + 4 * f .cpu
  if z.1.1 < c ∧ z.1.2 < m then
    let result := online f D A c k z.1.1 b z.2
    let obs := observe k z.1.1 z.1.2 result.value.trace
    ⟨obs.value, start + result.steps + obs.steps * f .cpu⟩
  else ⟨false, start⟩

theorem guess_iff (c m k : Nat) (b : Bool) (z : (Nat × Nat) × Coins Ω K) :
    (guess f D A c m k b z).value = true ↔
    z.1.1 < c ∧ z.1.2 < m ∧ z.2 ∈ UpdateGuess.event D A c k z.1.1 z.1.2 b := by
  rw [guess]
  dsimp only
  split
  · rename_i h
    simp only [observe_iff, online_value, h.1, h.2, true_and, UpdateGuess.event, Set.mem_ofPred_eq]
  · rename_i h
    simp only [Bool.false_eq_true, false_iff]
    exact fun hz ↦ h ⟨hz.1, hz.2.1⟩

def guessBound (q v u : Nat) := 5 * u + onlineBound q u + observeBound q v * u

variable {f D A}

theorem guess_steps (hA : Game.QueryBound A q) (hf : Covered f u) (c m k : Nat)
    (b : Bool) (z : (Nat × Nat) × Coins Ω K)
    (views : z.1.1 < c → z.1.2 < m →
      ViewBound (D.run A c k z.1.1 b z.2).trace.log v) :
    (guess f D A c m k b z).steps ≤ guessBound q v u := by
  have start : f .draw + 4 * f .cpu ≤ 5 * u := by
    have := hf .draw
    have := hf .cpu
    omega
  unfold guessBound
  simp only [guess]
  split
  · rename_i h
    have hv := views h.1 h.2
    rw [← online_value f] at hv
    exact Nat.add_le_add (Nat.add_le_add start (online_steps hA hf D _ _ _ _ _))
      (Nat.mul_le_mul (observe_steps (online_length f D hA _ _ _ _ _) hv) (hf .cpu))
  · exact start.trans (by omega)

theorem guess_steps_of_compromise (hA : Game.QueryBound A q) (hf : Covered f u)
    (hv : CompromiseBound D k v) (c m : Nat) (b : Bool) (z : (Nat × Nat) × Coins Ω K) :
    (guess f D A c m k b z).steps ≤ guessBound q v u :=
  guess_steps hA hf _ _ _ _ _ (fun _ _ ↦ run_views hv _ _ _ _ _)

theorem guess_poly {q v u : Nat → Nat} (hq : PolyBound q) (hv : PolyBound v) (hu : PolyBound u) :
    PolyBound (fun z ↦ guessBound (q z) (v z) (u z)) :=
  (((PolyBound.const 5).mul hu).add (online_poly hq hu)).add ((observe_poly hq hv).mul hu)

section Probability

variable (f : Fees) (Q : Source U Ω S R (Bits n)) (A : Game.Player U R)

theorem guess_trial (c m k : Nat) (b : Bool) :
    {z | (guess f Q A c m k b z).value = true} = UpdateGuess.trial Q A c m k b := by
  ext z
  exact guess_iff f Q A c m k b z

variable [MeasurableSpace Ω] (μ : Measure (Coins Ω (Bits n)))

theorem guess_prob (c m k : Nat) (b : Bool) :
    ((UpdateGuess.draw c m).prod μ).real {z | (guess f Q A c m k b z).value = true} =
      UpdateGuess.prob Q μ A c m k b := by
  rw [guess_trial]
  rfl

variable [Countable Ω] [MeasurableSingletonClass Ω]

theorem measurable_guess (c m k : Nat) (b : Bool) :
    MeasurableSet {z | (guess f Q A c m k b z).value = true} := by
  rw [guess_trial]
  exact UpdateGuess.measurable_trial _ _ _ _ _ _

theorem guess_signed [IsFiniteMeasure μ] (c m k : Nat) :
    ((c*m : Nat) : ℝ) *
      (((UpdateGuess.draw c m).prod μ).real {z | (guess f Q A c m k true z).value = true} -
       ((UpdateGuess.draw c m).prod μ).real {z | (guess f Q A c m k false z).value = true}) =
      ∑ i ∈ Finset.range c, ∑ j ∈ Finset.range m,
        (μ.real (UpdateGuess.event Q A c k i j true) -
          μ.real (UpdateGuess.event Q A c k i j false)) := by
  rw [guess_prob, guess_prob]
  exact UpdateGuess.signed _ _ _ _ _ _

end Probability

end Proofs.BeeKEM.Security.Cost
