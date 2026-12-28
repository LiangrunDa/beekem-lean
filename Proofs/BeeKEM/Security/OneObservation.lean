module

public import Proofs.BeeKEM.Security.ReadOnce
public import Proofs.BeeKEM.Security.SessionPredicate

@[expose] public section

namespace Proofs.BeeKEM.Security.OneSession

open MeasureTheory IdealSecret SingleChallenge
open SessionExample (Phase graph)

variable {Ω : Type} {P : Suite} {n : Nat} {i l j : Nat}

theorem replay_unique {v : Version P} {y : Bits n} {s : Phase}
    {a : Strategy Unit (Response P n)} (hi : j ≤ i) (hl : j ≤ l)
    (left : replay v y i j s a ≠ none) (right : replay v y l j s a ≠ none) :
    i = l := by
  induction a generalizing j s with
  | stop b => simp [replay, Nat.not_lt.mpr hi] at left
  | ask r next ih =>
    rw [replay] at left right
    split at left
    next gi =>
      split at right
      next gl =>
        have ei := gi.resolve_left (Nat.not_lt.mpr hi)
        have el := gl.resolve_left (Nat.not_lt.mpr hl)
        have eq := ei.symm.trans el
        have one : r.cost ≤ 1 := by cases r <;> simp [Request.cost]
        by_cases earlier : j+r.cost ≤ i
        · have other : j+r.cost ≤ l := by
            by_contra! bad
            simp [bad, Nat.not_lt.mpr earlier] at eq
          have ni : ¬ (j = i ∧ r.cost ≠ 0) := by omega
          have nl : ¬ (j = l ∧ r.cost ≠ 0) := by omega
          simp only [ni, nl, ite_false, ne_eq, Option.map_eq_none_iff] at left right
          exact ih _ earlier other left right
        · have other : ¬ j+r.cost ≤ l := by
            intro le
            simp [Nat.lt_of_not_ge earlier, Nat.not_lt.mpr le] at eq
          omega
      next => contradiction
    next => contradiction

def inspectAt (A : Player P n) (k i : Nat) (pk : P.PK) (v : Version P) (z : Bits n) : Bool :=
  match replay v z i 0 .ready (A (.inl (some pk, none))) with
  | none => false
  | some t => checkLog k t.log && t.guess

def observe (A : Player P n) (c k : Nat) (pk : P.PK) (v : Version P) (z : Bits n) : Bool :=
  (List.range c).any fun i ↦ inspectAt A k i pk v z

theorem inspect_unique {A : Player P n} {k : Nat} {pk : P.PK} {v : Version P} {z : Bits n}
    (left : inspectAt A k i pk v z = true) (right : inspectAt A k l pk v z = true) : i = l := by
  refine replay_unique (v := v) (y := z) (s := .ready) (a := A (.inl (some pk, none)))
    (Nat.zero_le _) (Nat.zero_le _) ?_ ?_
  · intro no
    simp [inspectAt, no] at left
  · intro no
    simp [inspectAt, no] at right

namespace Data

variable (D : Data Ω P n) (A : Player P n) (c k : Nat)

def atIndex (i : Nat) (b : Bool) : Set (Ω × Bits n) :=
  {ω | inspectAt A k i (D.initial ω.1) (D.version ω.1)
    (if b then D.secret ω.1 else ω.2) = true}

def event (c k : Nat) (b : Bool) : Set (Ω × Bits n) :=
  {ω | observe A c k (D.initial ω.1) (D.version ω.1)
    (if b then D.secret ω.1 else ω.2) = true}

theorem observe_iff {i : Nat} (hi : i < c) (b : Bool) (ω : Coins Ω (Bits n)) :
    ω ∈ D.controller.activeEvent A c k i b ↔ (ω.1, ω.2 i) ∈ D.atIndex A k i b := by
  let w := world c i b
  have eq : w i = b := by simp [w, world, hi]
  have sim := D.replay_start A k ω w i
  rw [eq] at sim
  change Game.Accept k true (D.controller.source.game.run A k w ω) ∧
      D.controller.active A k w i ω = true ↔
    inspectAt A k i (D.initial ω.1) (D.version ω.1) (if b then D.secret ω.1 else ω.2 i) = true
  cases yes : D.controller.active A k w i ω <;>
    simp [inspectAt, sim, yes, Game.Accept, D.run_graph, checkLog_iff]

theorem event_eq (b : Bool) :
    D.event A c k b = ⋃ i ∈ Finset.range c, D.atIndex A k i b := by
  ext x
  simp [event, observe, atIndex]

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem active_prob {i : Nat} (hi : i < c) (b : Bool) :
    (law μ (uniform n)).real (D.controller.activeEvent A c k i b) =
      (μ.prod (uniform n)).real (D.atIndex A k i b) := by
  have hp : MeasurePreserving (fun ω : Coins Ω (Bits n) ↦ (ω.1, ω.2 i))
      (law μ (uniform n)) (μ.prod (uniform n)) :=
    (MeasurePreserving.id μ).prod (measurePreserving_eval_infinitePi (fun _ : Nat ↦ uniform n) i)
  rw [← hp.measureReal_preimage (Set.to_countable _).measurableSet.nullMeasurableSet]
  exact measureReal_congr (ae_of_all _ (D.observe_iff A c k hi b))

theorem event_prob (b : Bool) :
    (μ.prod (uniform n)).real (D.event A c k b) =
      ∑ i ∈ Finset.range c, (law μ (uniform n)).real (D.controller.activeEvent A c k i b) := by
  have separate : Set.PairwiseDisjoint (↑(Finset.range c))
      (fun i ↦ D.atIndex A k i b) := by
    intro i _ l _ ne
    exact Set.disjoint_left.mpr fun _ hit hit' ↦ ne (inspect_unique hit hit')
  rw [D.event_eq, measureReal_biUnion_finset separate (fun _ _ ↦ (Set.to_countable _).measurableSet)]
  exact Finset.sum_congr rfl fun i hi ↦ (D.active_prob A c k μ (Finset.mem_range.mp hi) b).symm

theorem ki_eq {l : Nat} (budget : D.controller.source.game.Budget A c l) (hk : 1 ≤ k) :
    D.controller.source.game.ki (law μ (uniform n)) A k =
      |(μ.prod (uniform n)).real (D.event A c k true) -
        (μ.prod (uniform n)).real (D.event A c k false)| := by
  rw [Controller.ki_active_sum _ budget hk, Finset.sum_sub_distrib, D.event_prob, D.event_prob]

end Data
end Proofs.BeeKEM.Security.OneSession
