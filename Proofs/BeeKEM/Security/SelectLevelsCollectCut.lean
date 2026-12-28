module

public import Proofs.BeeKEM.Security.SelectLevelsCollectCap

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (k : Nat) (i : Slot q)

def outer (A : Veil.Player (User m) P n) :=
  LateKeys.guard (LateKeys.allow 1 i) 1 (Redact.overlay fill 1 (cut fill (i.val+1) k A))

theorem within {A : Veil.Player (User m) P n} (ok : LateKeys.Ceiling (i.val+1) A) :
    LateKeys.Within 1 i (outer fill k i A) :=
  LateKeys.Within.guard (cut_bound fill _ k ok) fill 1

variable (c : Nat) (D : Data U Ω P n) (f : Transform Ω n)
    (ω : Coins Ω (Bits n)) (w : Nat → Bool)

theorem drop_cap (pos : 0 < k) (A : Veil.Player U P n) :
    Game.Accept 1 true ((D.derived f).game.run (LateKeys.sanitize fill c (cut fill c k A)) 1 w ω) ↔
    Game.Accept 1 true ((D.derived f).game.run (LateKeys.sanitize fill c (inner fill c k A)) 1 w ω) := by
  have le : 1 ≤ k := pos
  let B := collect fill c (EndFilter.wrap (Veil.test k) A)
  have a := (Narrow.rebuilt fill c 1 k D f ω w (Veil.limit (Narrow.top U k) B)).1
  have b := (Narrow.rebuilt fill c 1 k D f ω w B).1
  rw [min_eq_left le] at a b
  have same :
      (D.derived f).game.run (Narrow.player fill c 1 (Veil.limit (Narrow.top U k) B)) k w ω =
        (D.derived f).game.run (Narrow.player fill c 1 B) k w ω :=
    capped fill c k D f ω w 0 ((D.derived f).game.init k ω).1 Observe.start 0
      (B ((D.derived f).game.init k ω).2)
  unfold cut inner
  rw [(Narrow.run D f ω w le _).accept,(Narrow.run D f ω w le _).accept,a,b,same]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Collect
