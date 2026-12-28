module

public import Proofs.BeeKEM.Security.ScreenFlow
public import Proofs.BeeKEM.Security.LiveOpen

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Screen

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

open Public

def Lists (I : Inputs U P) : Prop :=
  ∀ u ps, (I.compromise u ps).map Prod.fst = ps

variable [DecidableEq U] {I J : Inputs U P} {k : Nat}
    (known : P.PK → Bool) {roots : Root U P → Prop}

theorem snapshot_pass (listed : Lists I) (g : Option (Public.Group U P)) (u : U) :
    pass (n := n) known (.compromise u) (.inl (.snapshot (I.snapshot g k u))) = true ↔
      ∀ p ∈ I.retained g k u, known p = true := by
  rw [pass_iff]
  have h : (I.snapshot g k u).held.map Prod.fst = I.retained g k u := listed u _
  constructor
  · intro ok
    rw [← h]
    exact ok u (I.snapshot g k u) (List.mem_singleton_self _)
  · intro ok x z hz
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp hz)
    rwa [h]

theorem missing {s : Public.State U P} {u : U} (ls : Lists I)
    (no : ¬ ∀ p ∈ I.retained s.1 k u, known p = true)
    (j : Nat) (save : Transcript U → T)
    (next : Archive.Response U P n → Strategy U (Archive.Response U P n)) :
    I.script k s j save (guard known (.ask (.compromise u) next)) =
      .stop (save ((Transcript.mk (Public.graph s) [] false false).record
        (.compromise u) (I.plain k s (.compromise u)))) := by
  have fail := mt (snapshot_pass (n := n) known ls s.1 u).mp no
  simp only [guard, Inputs.script, Inputs.plain, Inputs.process, Public.reading, fail]
  rfl

theorem guard_script {s : Public.State U P} {a : Strategy U (Archive.Response U P n)}
    (many : I.FollowsOpen k roots (fun _ _ ↦ True) s a)
    (initial : I.initial = J.initial)
    (patch : ∀ p, roots p → I.patch p.author p.op p.tree = J.patch p.author p.op p.tree)
    (left : Lists I) (right : Lists J) (held : I.Agrees J (fun _ p ↦ known p = true))
    (j : Nat) (save : Transcript U → T) :
    I.script k s j save (guard known a) = J.script k s j save (guard known a) := by
  induction a generalizing s j save with
  | stop => rfl
  | ask r next ih =>
    by_cases ok : I.OpenAt k roots (fun _ p ↦ known p = true) s.1 r
    · have step := I.plain_eq J (s := s) (k := k) (ok.needs initial patch held)
      rw [guard, Inputs.script, Inputs.script]
      dsimp only
      rw [← step]
      apply congrArg _
      funext y
      split
      · exact ih y (many.2 y) _ _
      · rfl
    · cases r with
      | compromise u =>
        rw [Inputs.OpenAt] at ok
        have bad := ok
        rw [Inputs.retained_eq initial] at bad
        rw [missing known left ok, missing known right bad]
        rfl
      | _ => exact False.elim (ok many.1)

end Proofs.BeeKEM.Security.Live.Screen
