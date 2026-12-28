module

public import Proofs.BeeKEM.Security.SelectLevelsVetoActual

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Y W : Type} {d j k u v : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (p : Check (User m) (Response (User m) P n) σ) (k : Nat)

def OnScores (q : Nat) (f : Transform (Draw P m q h) n)
    (C : Draw P m q h → Actor.Code P m n σ) : Prop :=
  let G := ((generate m q h hh K e).derived f).game
  ∀ b, ∀ᵐ ω ∂law (draws S m q h) (uniform n),
    Game.Accept k true (G.run ((C ω.1).player (q+1)) k (fun _ ↦ b) ω) →
      declined (C ω.1) p G k ω (fun _ ↦ b) (q+1) = false

theorem zero {f : Transform (Draw P m q h) n} {C : Draw P m q h → Actor.Code P m n σ}
    (ok : OnScores hh K e S p k q f C) (b : Bool) :
    (law (draws S m q h) (uniform n)).real
      ((generate m q h hh K e).derivedEvent f
        (fun x ↦ (machine (C x) p false).player (q+1)) k b) = 0 := by
  refine Eq.trans (measureReal_congr (t := ∅) ?_) measureReal_empty
  filter_upwards [ok b] with ω yes
  rw [Set.mem_empty_iff_false]
  exact iff_false_intro (fun hit ↦ by
    have both := (accept (C ω.1) p ((generate m q h hh K e).derived f).game
      k ω (fun _ ↦ b) (q := q+1)).mp hit
    exact Bool.false_ne_true ((yes both.1).symm.trans both.2))

theorem flex_zero (enc : P.DK → Bits n) (decode : Bits n → P.SK) (T : Actor.Tagged P m n q σ)
    (ok : OnScores hh K e S p k q (Derived.transform enc decode)
      (fun x ↦ (T (Derived.tags x)).value)) :
    diff (Derived.rate hh K e enc decode S (Actor.select (tagged p false T)) k) = 0 :=
  sub_eq_zero.mpr ((zero _ _ _ _ _ _ ok true).trans (zero _ _ _ _ _ _ ok false).symm)

theorem raw_zero (q : Nat) (A : Actor.Code P m n σ)
    (ok : OnScores hh K e S p k q Data.unchanged (fun _ ↦ A)) :
    diff (Plain.rate (q := q) hh K e S ((machine A p false).player (q+1)) k) = 0 := by
  have eq (b : Bool) := zero _ _ _ _ _ _ ok b
  unfold Data.derivedEvent at eq
  simp only [Data.original] at eq
  exact sub_eq_zero.mpr ((eq true).trans (eq false).symm)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Veto
