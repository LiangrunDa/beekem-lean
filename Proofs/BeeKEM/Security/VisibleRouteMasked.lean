module

public import Proofs.BeeKEM.Security.VisibleRouteProjected
public import Proofs.BeeKEM.Security.VisibleRouteCouple

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow

open Agreement IdealSecret SingleChallenge Online

variable {U Ω : Type} {P : Suite} {n v k : Nat}

def masked (p : Veil.Plan U) (t : Transcript U) : Transcript U :=
  {t with log := maskLog p 0 t.log}

variable [DecidableEq U] (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool) (p : Veil.Plan U)
    (A : Veil.Player U P n) (fill : P.SK)
    (pos : 0 < v) (le : v ≤ k) (cap : ∀ d x, min (p d x).value k ≤ v)

local notation "G" => Source.game (D.derived f)

include le cap in
theorem outside :
    ((G).run (Veil.guard p k (Redact.overlay fill k A)) v w ω).log =
      maskLog p 0 ((G).run (Redact.player fill p A) k w ω).log := by
  let B := EndFilter.wrap (Veil.test k) (Redact.overlay fill k A)
  have same := congrArg Transcript.log (limit D f ω w p B le cap)
  dsimp only [Public.visible,B] at same
  conv at same => rhs; rw [Veil.commute,EndFilter.actual]
  rw [← (Redact.actual fill k p D f ω w A).1]
  exact (mask_log D f ω w p B).trans (congrArg (maskLog p 0) same)

include pos le cap in
theorem exact_hit {i : Nat}
    (hit : Screen.Accept v i (Public.visible
      ((G).run (Veil.guard p k (Redact.overlay fill k A)) v w ω))) :
    let t := Public.visible ((G).run (Redact.player fill p A) k w ω)
    Screen.Accept k i t ∧ Public.visible
      ((G).run (Veil.guard p k (Redact.overlay fill k A)) v w ω) = masked p t := by
  have pair := restore D f ω w p A fill pos le cap
  have good := pair.mark hit
  refine ⟨good,?_⟩
  exact Public.visible_eq (b := masked p ((G).run (Redact.player fill p A) k w ω))
    ⟨pair.same.dag,outside D f ω w p A fill le cap,hit.1.2.trans good.1.2.symm⟩ rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.VisibleRoute.Narrow
