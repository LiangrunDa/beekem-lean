module

public import Proofs.BeeKEM.Security.VisibleRouteCoherent

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent

theorem factor {R X Y : Type} (obs : R → X) (valid : R → Prop)
    (faithful : ∀ u v, valid u → valid v → obs u = obs v → u = v) (f : R → Y) :
    ∃ g : R → Y, (∀ u, valid u → g u = f u) ∧
      (∀ u v, obs u = obs v → g u = g v) ∧ (∀ u, ∃ v, obs v = obs u ∧ g u = f v) := by
  have fiber (x : Set.range obs) : ∃ y : Y,
      (∀ u, valid u → obs u = x.val → y = f u) ∧ ∃ v, obs v = x.val ∧ y = f v := by
    by_cases ok : ∃ v, valid v ∧ obs v = x.val
    · obtain ⟨v,good,eq⟩ := ok
      exact ⟨f v,fun u validU e ↦ congrArg f (faithful v u good validU (eq.trans e.symm)),
        v,eq,rfl⟩
    obtain ⟨v,eq⟩ := x.property
    exact ⟨f v,fun u hu eu ↦ (ok ⟨u,hu,eu⟩).elim,v,eq,rfl⟩
  choose h spec using fiber
  let project (u : R) : Set.range obs := ⟨obs u,u,rfl⟩
  exact ⟨fun u ↦ h (project u),fun u good ↦ (spec _).1 u good rfl,
    fun _ _ eq ↦ congrArg h (Subtype.ext eq),fun u ↦ (spec (project u)).2⟩

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n : Nat} (D : Data U Ω P n)

def observe (v : Snapshot U P) :=
  ({v with held := []},v.held.map Prod.fst)

theorem faithful (steady : ∀ a b, D.keys a = D.keys b) (v y : Snapshot U P)
    (ok : Valid D v) (other : Valid D y) (eq : observe v = observe y) : v = y := by
  have shape : y = {v with held := y.held} := by
    have base := (Prod.mk.inj eq).1
    exact congrArg (fun s : Snapshot U P ↦ {s with held := y.held}) base.symm
  have tail := unique D steady ok (shape ▸ other : Valid D {v with held := y.held})
    (Prod.mk.inj eq).2.symm
  exact (shape.trans (congrArg (fun l ↦ {v with held := l}) tail)).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Coherent
