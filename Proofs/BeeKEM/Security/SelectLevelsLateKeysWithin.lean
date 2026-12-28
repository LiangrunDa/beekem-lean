module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysKeep

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Family.Paths

def Within (k : Nat) (i : Slot q) (A : Player (User m) P n) :=
  Ceiling (i.val+1) A ∧ Complies (allow k i) A

variable {i : Slot q} {A B : Player (User m) P n}

theorem Within.paths (ok : Within k i A) (sub : ∀ y, From (A y) (B y)) :
    Within k i B := ⟨ok.1.paths sub,ok.2.paths sub⟩

theorem Within.guard (ok : Ceiling (i.val+1) A) (fill : P.SK) (k : Nat) :
    Within k i (LateKeys.guard (allow k i) k (Redact.overlay fill k A)) :=
  ⟨ok.guard _ _ _,complies _ _⟩

theorem Within.no_short (ok : Within k i A) (D : Data (User m) Ω P n)
    (f : Transform Ω n) (ω : Coins Ω (Bits n)) (w : Nat → Bool) (a : Slot q) :
    ¬ PrefixClock.short k a ((D.derived f).game.run A k w ω) := by
  intro bad
  obtain ⟨hit,x,s,leak,lt⟩ := PrefixClock.short_iff.mp bad
  obtain ⟨u,d,h⟩ := hit.2.1
  have le := ok.1.actual D f k ω w u d _ h
  have pass := clear D f k ω w i ok.2
  exact lt.not_ge (pass.down le_rfl le x s leak)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
