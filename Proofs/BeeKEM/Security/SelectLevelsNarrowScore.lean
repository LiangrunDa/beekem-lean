module

public import Proofs.BeeKEM.Security.SelectLevelsNarrowSim

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable (fill : P.SK) (c b k : Nat)

theorem gate (F : EndFilter.Test U) (d s : Observe.State U) (a : Strategy U (Response U P n)) :
    adapt fill c b d (EndFilter.gate F s a) = EndFilter.gate F s (adapt fill c b d a) := by
  induction a generalizing d s with
  | stop => rfl
  | ask r next ih => simp only [EndFilter.gate,adapt,ih]

theorem commute (F : EndFilter.Test U) (A : Veil.Player U P n) :
    player fill c b (EndFilter.wrap F A) = EndFilter.wrap F (player fill c b A) :=
  funext fun _ ↦ gate fill c b F _ _ _

def inner (A : Veil.Player U P n) :=
  Redact.overlay fill k (EndFilter.wrap (Veil.test k) A)

theorem score (hb : 0 < b) (pos : 0 < k)
    (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (w : Nat → Bool) (A : Veil.Player U P n) :
    Game.Accept (min b k) true ((D.derived f).game.run
      (LateKeys.sanitize fill c (inner fill k A)) (min b k) w ω) ↔
      Game.Accept k true ((D.derived f).game.run (player fill c b A) k w ω) := by
  unfold inner
  rw [(run D f ω w (min_le_right b k) _).accept,
    (rebuilt fill c b k D f ω w _).1,commute,EndFilter.actual]
  constructor
  · intro hit
    have h := Bool.and_eq_true_iff.mp hit.2
    exact ⟨(Cost.check_iff _ _ _).mp h.2,h.1⟩
  · intro hit
    exact ⟨hit.1.shorten (lt_min hb pos) (min_le_right b k),
      Bool.and_eq_true_iff.mpr ⟨hit.2,(Cost.check_iff _ _ _).mpr hit.1⟩⟩

def outer (i : Slot q) (A : Veil.Player (User m) P n) :=
  let w := min b k
  LateKeys.guard (LateKeys.allow w i) w (Redact.overlay fill w (inner fill k A))

theorem within {i : Slot q} {A : Veil.Player (User m) P n} (ok : LateKeys.Ceiling (i.val+1) A) :
    LateKeys.Within (min b k) i (outer fill b k i A) :=
  LateKeys.Within.guard (A := inner fill k A)
    (fun y ↦ ((ok y).gate (Veil.test k) Observe.start).extend fill k y none) fill _

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Narrow
