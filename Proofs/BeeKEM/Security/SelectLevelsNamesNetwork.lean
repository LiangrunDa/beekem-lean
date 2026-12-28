module

public import Proofs.BeeKEM.Security.SelectLevelsNamesBatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {U V : Type} (f : U ↪ V)

def net (N : Network U P) : Network V P :=
  ⟨N.dag,f N.creator,N.initial,fun i ↦ msg f (N.msg i)⟩

theorem payload (N : Network U P) (s : View) :
    (net f N).payload s = (N.payload s).map (msg f) := by
  simp only [net,Network.payload,List.map_map,Function.comp_def]

variable [DecidableEq U] [DecidableEq V]

theorem materialize (N : Network U P) (s : View) :
    tree f (N.materialize s) = (net f N).materialize s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases yes : s.Nonempty
    · have prev := ih _ (N.dag.prior_lt yes)
      conv_lhs => rw [Network.materialize,dite_eq_left yes]
      conv_rhs => rw [Network.materialize,dite_eq_left yes]
      rw [payload]
      change tree f (if s = N.dag.atEvent (s.max' yes) then _ else _) =
        if s = N.dag.atEvent (s.max' yes) then
          (msg f (N.msg (s.max' yes))).apply ((net f N).materialize (N.dag.prior s))
        else Batch.merge ((net f N).materialize (N.dag.prior s)) ((N.payload s).map (msg f))
      split <;> simp only [apply_msg,batch,prev]
    rw [Network.materialize,dite_eq_right yes,Network.materialize,dite_eq_right yes]
    rfl

theorem materialize_eq {N : Network U P} {N' : Network V P} {s : View}
    (creator : f N.creator = N'.creator) (initial : N.initial = N'.initial)
    (eq : Cone.SamePast N.dag N'.dag s) (same : ∀ i ∈ s, msg f (N.msg i) = N'.msg i) :
    tree f (N.materialize s) = N'.materialize s :=
  (materialize f N s).trans
    (Cone.materialize_eq (N := net f N) (N' := N') creator initial eq same)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Names
