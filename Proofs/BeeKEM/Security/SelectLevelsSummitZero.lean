module

public import Proofs.BeeKEM.Security.SelectLevelsSummitBranch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω Y : Type} [DecidableEq U] {d j k u v : Nat}

open Wide.Select.Common.Pack
variable {c : Nat}

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n) (S : Sources P Unit)
    (k : Nat)
    (p : Veto.Check (User m) (Response (User m) P n) σ) (a : Slot q)

def OnScores (f : Transform (Draw P m q h) n)
    (C : Draw P m q h → Actor.Code P m n σ) : Prop :=
  let G := ((generate m q h hh K e).derived f).game
  ∀ b, ∀ᵐ ω ∂law (draws S m q h) (uniform n),
    let t := G.run ((C ω.1).player (q+1)) k (fun _ ↦ b) ω
    Game.Accept k true t → top t.log = a.val+1 →
      Veto.declined (C ω.1) p G k ω (fun _ ↦ b) (q+1) = false

theorem zero {f : Transform (Draw P m q h) n} {C : Draw P m q h → Actor.Code P m n σ}
    (ok : OnScores hh K e S k p a f C) (b : Bool) :
    (law (draws S m q h) (uniform n)).real
      (branch (generate m q h hh K e) f k C p b a false) = 0 := by
  refine Eq.trans (measureReal_congr (t := ∅) ?_) measureReal_empty
  filter_upwards [ok b] with ω yes
  rw [Set.mem_empty_iff_false,rejected,event_iff]
  exact iff_false_intro (fun hit ↦
    Bool.false_ne_true ((yes hit.1.1 hit.1.2).symm.trans hit.2))

theorem flex_zero (enc : P.DK → Bits n) (decode : Bits n → P.SK) (T : Actor.Tagged P m n q σ)
    (ok : OnScores hh K e S k p a (Derived.transform enc decode)
      (fun x ↦ (T (Derived.tags x)).value)) :
    diff (Derived.rate hh K e enc decode S
      (fun ids ↦ part (a.val+1) (Actor.select (Veto.tagged p false T) ids)) k) = 0 :=
  sub_eq_zero.mpr ((zero _ _ _ _ _ _ _ ok true).trans (zero _ _ _ _ _ _ _ ok false).symm)

theorem raw_zero (A : Actor.Code P m n σ)
    (ok : OnScores hh K e S k p a Data.unchanged (fun _ ↦ A)) :
    diff (Plain.rate (q := q) hh K e S
      (part (a.val+1) ((Veto.machine A p false).player (q+1))) k) = 0 := by
  have eq (b : Bool) := zero _ _ _ _ _ _ _ ok b
  unfold branch event Data.derivedEvent at eq
  simp only [Data.original] at eq
  exact sub_eq_zero.mpr ((eq true).trans (eq false).symm)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Summit
