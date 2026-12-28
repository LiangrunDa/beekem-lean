module

public import Proofs.BeeKEM.Security.SelectLevelsBlocked

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Wallet

open Groups Phase.Private.Single
variable {L : Nat} (C : Menu m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q) (i : Slot q)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

open Neighborhood (Coord)
open Lottery.Pins (positions)

noncomputable def blockedRate :=
  originalRate hh K e f k A S (fun _ t ↦ Screen.Accept k i.val t ∧ Blocked k i t)

noncomputable def overflow (d : Nat) :=
  originalRate hh K e f k A S (fun _ t ↦
    Screen.Accept k i.val t ∧ ¬ Blocked k i t ∧ d < (positions k i t).card)

theorem blocked_le (b : Bool) : blockedRate hh K e f k A i S b ≤ rate C hh K e f k A i S b :=
  measureReal_mono fun _ hit ↦ rejected_of_blocked C hit.1 hit.2

variable {d : Nat} {T : CoveringArray.Table (Coord m q) L} (pos : 0 < L)
    (cover : CoveringArray.Covers d T)

theorem saturated (full : CoveringArray.Covers (q-1) T)
    (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) :
    rate (Cover.menu T pos) hh K e f k A i S = blockedRate hh K e f k A i S := by
  funext b
  unfold rate blockedRate originalRate
  congr 1
  ext w
  exact budget_rejected pos full ((limit (Derived.tags w.1)).length
    ((generate m q h hh K e).derived f).game k (fun _ ↦ b) w)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

include cover

theorem overflow_le (b : Bool) :
    rate (Cover.menu T pos) hh K e f k A i S b - blockedRate hh K e f k A i S b ≤
      overflow hh K e f k A i S d b := by
  let D := generate m q h hh K e
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  let bad := fun (_ : Draw P m q h) (t : Transcript (User m)) ↦ Screen.Accept k i.val t ∧ Blocked k i t
  let miss := fun (_ : Draw P m q h) ↦ rejected (Cover.menu T pos) k i
  have sub : Endpoint.actual D f B k bad b ⊆ Endpoint.actual D f B k miss b :=
    fun _ hit ↦ rejected_of_blocked _ hit.1 hit.2
  unfold rate blockedRate originalRate
  rw [← measureReal_sdiff sub (Endpoint.measurable D f B k bad b)]
  refine measureReal_mono ?_
  rintro w ⟨⟨yes,no⟩,ok⟩
  have good := fun h ↦ ok ⟨yes,h⟩
  refine ⟨yes,good,lt_of_not_ge fun small ↦ no ?_⟩
  exact array_cleared pos cover (not_not.mp (mt blocked_iff.mpr good)) small

theorem diff_le_overflow :
    |diff (rate (Cover.menu T pos) hh K e f k A i S) - diff (blockedRate hh K e f k A i S)| ≤
      max (overflow hh K e f k A i S d true) (overflow hh K e f k A i S d false) := by
  have low := blocked_le (Cover.menu T pos) hh K e f k A i S
  have high := overflow_le hh K e f k A i S pos cover
  rw [diff,diff,abs_sub_le_iff]
  exact ⟨le_max_of_le_left (by linarith only [low false,high true]),
    le_max_of_le_right (by linarith only [low true,high false])⟩

end Wallet

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
