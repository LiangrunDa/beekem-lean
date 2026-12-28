module

public import Proofs.BeeKEM.Security.VisibleRouteOperations
public import Proofs.BeeKEM.Security.VisibleRouteInherit
public import Proofs.BeeKEM.Security.VisibleRouteLocations
public import Proofs.BeeKEM.Security.VisibleRouteNarrow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow

open Agreement IdealSecret SingleChallenge Online

variable {U Ω : Type} {P : Suite} {n v k : Nat}

structure Coupled (v k : Nat) (s t : Transcript U) : Prop where
  same : OperationTrace.Same s t
  sub : Veil.Sub s.log t.log
  paid : Game.Accept v true s ↔ Game.Accept k true t

theorem Coupled.mark {s t : Transcript U} (pair : Coupled v k s t)
    {i : Nat} (hit : Screen.Accept v i s) : Screen.Accept k i t := by
  obtain ⟨score,⟨x,c,asked⟩,y,sent⟩ := hit
  exact ⟨pair.paid.mp score,⟨x,c,pair.sub.challenge _ _ _ asked⟩,y,
    (pair.sub.update _ _).mp sent⟩

theorem Coupled.full {m q h : Nat} {i : Slot q} {hh : 0 < h} {s t : Transcript (User m)}
    (pair : Coupled v k s t) (le : v ≤ k) (good : Cuts.Full hh k i t) :
    Cuts.Full hh v i s :=
  inherit_full pair.same pair.sub le good

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (p : Veil.Plan U)
    (A : Veil.Player U P n)

local notation "G" => Source.game (D.derived f)

theorem couple (pos : 0 < v) (le : v ≤ k) (cap : ∀ d x, min (p d x).value k ≤ v) :
    Coupled v k (Public.visible ((G).run (Veil.guard p k A) v w ω))
      (Public.visible ((G).run (Veil.limit p A) k w ω)) := by
  let B := EndFilter.wrap (Veil.test k) A
  have aligned := Veil.actual p D f v ω w B
  have same := trace p D f v ω w B
  have eq : Public.visible ((G).run (Veil.limit p B) v w ω) =
      Public.visible (EndFilter.accept (Veil.test k) ((G).run (Veil.limit p A) k w ω)) := by
    rw [limit D f ω w p B le cap]
    unfold B
    rw [Veil.commute,EndFilter.actual]
  let s := Public.visible ((G).run (Veil.run p B) v w ω)
  let t := Public.visible ((G).run (Veil.limit p A) k w ω)
  have ops : OperationTrace.Same s t := by
    have h : OperationTrace.Same s (Public.visible ((G).run (Veil.limit p B) v w ω)) :=
      ⟨same.dag,same.log⟩
    rw [eq] at h
    exact ⟨h.dag,h.log⟩
  have sub : Veil.Sub s.log t.log :=
    congrArg Transcript.log eq ▸ (show Veil.Sub s.log
      (Public.visible ((G).run (Veil.limit p B) v w ω)).log from aligned.log)
  have yes : s.guess = (t.guess && (Veil.test k t).value) :=
    aligned.guess.trans (congrArg Transcript.guess eq)
  refine ⟨ops,sub,?_⟩
  change Game.Accept v true s ↔ Game.Accept k true t
  rw [Game.Accept,Game.Accept,yes,Bool.and_eq_true]
  constructor
  · exact fun hit ↦ ⟨(Cost.check_iff _ _ _).mp hit.2.2,hit.2.1⟩
  intro hit
  refine ⟨?_,hit.2,(Cost.check_iff _ _ _).mpr hit.1⟩
  rw [ops.dag]
  exact sub.safe (hit.1.shorten pos le)

theorem restore (fill : P.SK) (pos : 0 < v) (le : v ≤ k)
    (cap : ∀ d x, min (p d x).value k ≤ v) :
    Coupled v k (Public.visible ((G).run (Veil.guard p k (Redact.overlay fill k A)) v w ω))
      (Public.visible ((G).run (Redact.player fill p A) k w ω)) := by
  rw [← (Redact.actual fill k p D f ω w A).1]
  exact couple D f ω w p _ pos le cap

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow
