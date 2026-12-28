module

public import Proofs.BeeKEM.Security.Label
public import Proofs.BeeKEM.Security.PriorUpdate
public import Proofs.BeeKEM.Security.MarkedSum

@[expose] public section

namespace Proofs.BeeKEM.Security.UpdateGuess

open MeasureTheory SingleChallenge IdealSecret

variable {U Ω S R : Type} [DecidableEq U] {P : Suite} {n c m k i j : Nat}
    {D : Controller U Ω S R P n} {A : Game.Player U (Controller.Reply n R)}

def Limit (D : Controller U Ω S R P n) (A : Game.Player U (Controller.Reply n R))
    (c m k : Nat) : Prop :=
  ∀ i < c, ∀ b ω,
    (Game.updateIds (D.source.game.run A k (world c i b) ω).log).length ≤ m

theorem of_queries (bound : Game.QueryBound A m) : Limit D A c m k :=
  fun i _ b ω ↦ bound.updates D.source.game k (world c i b) ω

theorem labeled_of_active (pub : D.Publishes) (limit : Limit D A c m k) (hi : i < c)
    {b : Bool} {ω : Coins Ω (Bits n)} (hit : D.active A k (world c i b) i ω = true) :
    let t := D.source.game.run A k (world c i b) ω
    ∃ j < m, label i t = some j ∧ ∃ u ctr e,
      target i t = some (.challenge u ctr e) ∧ Query.update u e ∈ history i t.log ∧
      (Game.updateIds t.log)[j]? = some e := by
  obtain ⟨u, ctr, e, request, issued⟩ := pub.prior_update_by hit
  obtain ⟨j, hj, eq, _, recorded⟩ := labeled request ⟨u, issued⟩
  exact ⟨j, hj.trans_le (limit i hi b ω), eq, u, ctr, e, request, issued, recorded⟩

variable (D A)

def kept (c m k i : Nat) (b : Bool) : Set (Coins Ω (Bits n)) :=
  {ω | ∃ j < m, label i (D.source.game.run A k (world c i b) ω) = some j}

def rest (c m k i : Nat) (b : Bool) :=
  Batch.event D.source.game A c k i b \ kept D A c m k i b

variable {D A}

theorem rest_eq (pub : D.Publishes) (limit : Limit D A c m k) (hi : i < c) :
    rest D A c m k i true = rest D A c m k i false := by
  have inclusion (b d : Bool) : rest D A c m k i b ⊆ rest D A c m k i d := by
    intro ω hw
    have no : D.active A k (world c i b) i ω = false := by
      cases hit : D.active A k (world c i b) i ω with
      | false => rfl
      | true =>
        obtain ⟨j, hj, yes, _⟩ := labeled_of_active pub limit hi hit
        exact (hw.2 ⟨j, hj, yes⟩).elim
    have same := Controller.inactive_eq (v := world c i d) no
      (fun j ne ↦ by simp [world, ne])
    simpa only [rest, Batch.event, kept, Set.mem_sdiff, Set.mem_ofPred_eq, same] using hw
  exact Set.Subset.antisymm (inclusion true false) (inclusion false true)

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
  (μ : Measure (Coins Ω (Bits n))) [IsProbabilityMeasure μ]

theorem split_event (D : Controller U Ω S R P n) (A : Game.Player U (Controller.Reply n R))
    (c m k i : Nat) (b : Bool) :
    μ.real (Batch.event D.source.game A c k i b) =
      (∑ j ∈ Finset.range m, μ.real (event D.source A c k i j b)) +
        μ.real (rest D A c m k i b) := by
  let X := Batch.event D.source.game A c k i b
  let E (j : Nat) := event D.source A c k i j b
  have meas : MeasurableSet (kept D A c m k i b) :=
    D.source.measurable_run A k (world c i b) fun t ↦ ∃ j < m, label i t = some j
  have each (j : Nat) : MeasurableSet (E j) := by
    dsimp only [E]
    rw [event_eq]
    exact D.source.measurable_run A k (world c i b) (Observe k i j)
  have disj : Set.PairwiseDisjoint (↑(Finset.range m)) E := by
    intro j _ l _ ne
    apply Set.disjoint_left.mpr
    intro ω left right
    exact ne (Option.some.inj (left.2.symm.trans right.2))
  have eq : X ∩ kept D A c m k i b = ⋃ j ∈ Finset.range m, E j := by
    ext ω
    simp only [X, E, kept, Batch.event, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_range, event_eq, Observe]
    exact ⟨fun h ↦ let ⟨j, hj, hit⟩ := h.2; ⟨j, hj, h.1, hit⟩,
      fun ⟨j, hj, yes, hit⟩ ↦ ⟨yes, j, hj, hit⟩⟩
  rw [← measureReal_inter_add_sdiff (μ := μ) (s := X) meas, eq,
    measureReal_biUnion_finset disj (fun j _ ↦ each j)]
  rfl

theorem sum_eq {l : Nat} (pub : D.Publishes) (budget : D.source.game.Budget A c l)
    (limit : Limit D A c m k) (hk : 1 ≤ k) :
    D.source.game.outputProb μ A k true (fun _ ↦ true) -
      D.source.game.outputProb μ A k true (fun _ ↦ false) =
      ∑ i ∈ Finset.range c, ∑ j ∈ Finset.range m, (μ.real (event D.source A c k i j true) -
        μ.real (event D.source A c k i j false)) := by
  rw [Controller.event_sum μ budget hk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [split_event μ D A c m k i true, split_event μ D A c m k i false,
    rest_eq pub limit (Finset.mem_range.mp hi), add_sub_add_right_eq_sub, Finset.sum_sub_distrib]

end Proofs.BeeKEM.Security.UpdateGuess
