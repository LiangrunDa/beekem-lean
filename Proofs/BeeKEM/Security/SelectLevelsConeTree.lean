module

public import Proofs.BeeKEM.Security.SelectLevelsFocusAll

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Finset

variable {g g' : DAG} {s v : View}

def SamePast (g g' : DAG) (s : View) : Prop :=
  ∀ i ∈ s, g.past i = g'.past i

theorem SamePast.sub (eq : SamePast g g' s) (le : v ⊆ s) : SamePast g g' v :=
  fun i mem ↦ eq i (le mem)

theorem SamePast.cuts (eq : SamePast g g' s) : g.cuts s = g'.cuts s := by
  unfold DAG.cuts
  apply filter_congr
  intro a _
  exact ⟨fun h i hi j hj lt le ↦ eq j hj ▸ h i hi j hj lt le,
    fun h i hi j hj lt le ↦ (eq j hj).symm ▸ h i hi j hj lt le⟩

theorem SamePast.cut (eq : SamePast g g' s) : g.cut s = g'.cut s := by
  by_cases pos : s.Nonempty
  · simp only [DAG.cut,dite_eq_left pos]
    have same {v w : View} (agree : v = w) (a : v.Nonempty) (b : w.Nonempty) :
        v.max' a = w.max' b := by subst w; rfl
    exact same eq.cuts _ _
  simp only [DAG.cut,dite_eq_right pos]

theorem SamePast.prior (eq : SamePast g g' s) : g.prior s = g'.prior s := by
  rw [DAG.prior,DAG.prior,eq.cut]

theorem SamePast.batch (eq : SamePast g g' s) : g.batch s = g'.batch s := by
  rw [DAG.batch,DAG.batch,eq.cut]

variable {U : Type} [DecidableEq U] {N N' : Network U P}

omit [DecidableEq U] in
theorem payload_eq (eq : SamePast N.dag N'.dag s) (msg : ∀ i ∈ s, N.msg i = N'.msg i) :
    N.payload s = N'.payload s := by
  rw [Network.payload,Network.payload,← eq.batch]
  exact List.map_congr_left fun i mem ↦ msg i (N.dag.batch_sub s ((mem_sort _).mp mem))

theorem materialize_eq (creator : N.creator = N'.creator) (initial : N.initial = N'.initial)
    (eq : SamePast N.dag N'.dag s) (msg : ∀ i ∈ s, N.msg i = N'.msg i) :
    N.materialize s = N'.materialize s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases yes : s.Nonempty
    · have sub := N.dag.prior_lt yes
      have prev := ih _ sub (eq.sub sub.1) (fun a ha ↦ msg a (sub.1 ha))
      have event : N.dag.atEvent (s.max' yes) = N'.dag.atEvent (s.max' yes) := by
        rw [DAG.atEvent,DAG.atEvent,eq _ (max'_mem s yes)]
      conv_lhs => rw [Network.materialize,dite_eq_left yes]
      conv_rhs => rw [Network.materialize,dite_eq_left yes]
      simp only [prev,← eq.prior,event,msg _ (max'_mem s yes),payload_eq eq msg]
    rw [Network.materialize,dite_eq_right yes,Network.materialize,dite_eq_right yes,
      creator,initial]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Cone
