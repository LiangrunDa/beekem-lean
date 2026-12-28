module

public import Proofs.BeeKEM.Security.VisibleRouteQuiet

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat} (D : Data U Ω P n)

def Valid (v : Snapshot U P) : Prop :=
  ∃ (s : Live.State U Ω P) (k : Nat) (x : U), D.Sourced s ∧ D.snapshot s k x = v

theorem unique (steady : ∀ a b, D.keys a = D.keys b) {v : Snapshot U P}
    {l : List (P.PK × P.SK)} (ok : Valid D v) (other : Valid D {v with held := l})
    (pub : l.map Prod.fst = v.held.map Prod.fst) : l = v.held := by
  have consistent {w : Snapshot U P} (real : Valid D w) :
      ∃ a, w.held = (w.held.map Prod.fst).map (fun p ↦ (p,(D.keys a).sk p)) := by
    obtain ⟨s,k,x,src,rfl⟩ := real
    refine ⟨s.seed,?_⟩
    rw [← D.snapshot_project s src k x]
    simp only [Public.Inputs.snapshot,Data.publicInputs,List.map_map,Function.comp_def]
  obtain ⟨a,first⟩ := consistent ok
  obtain ⟨b,second⟩ := consistent other
  change l = (l.map Prod.fst).map (fun p ↦ (p,(D.keys b).sk p)) at second
  rw [pub,steady b a] at second
  exact second.trans first.symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent
