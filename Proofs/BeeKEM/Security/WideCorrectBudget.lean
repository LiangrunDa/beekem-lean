module

public import Proofs.BeeKEM.Security.WideCorrect
public import Proofs.BeeKEM.Security.GeneralSeriesRegister

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

namespace Correct

theorem count_poly {m q h : Nat → Nat} (hm : PolyBound m) (hq : PolyBound q)
    (hh : PolyBound h) : PolyBound (fun z ↦ count (m z) (q z) (h z)) := by
  have part := (hq.add (PolyBound.const 1)).mul hh
  exact (hm.add (PolyBound.const 1)).add (part.add part)

theorem factor_poly {m q h : Nat → Nat} (hm : PolyBound m) (hq : PolyBound q)
    (hh : PolyBound h) :
    PolyBound (fun z ↦ (q z + 1) * h z * count (m z) (q z) (h z)) :=
  ((hq.add (PolyBound.const 1)).mul hh).mul (count_poly hm hq hh)

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n q h m k : Nat}

theorem earlier_adds (D : Data U Ω P n) (A : Game.Player U (Controller.Reply n (Reply U P)))
    (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    {i : Nat} (hi : i ∈ (D.controller.final A k w ω).seen) :
    let N := (D.controller.final A k w ω).net
    addCountOn N (N.dag.past i) ≤ i-1 := by
  let y := D.controller.final A k w ω
  have sub : y.net.dag.past i ⊆ Finset.Ioo 0 i := by
    intro j hj
    exact Finset.mem_Ioo.mpr
      ⟨(D.numbered.present _ _ (y.closed i hi hj)).1, y.net.dag.ranked hj⟩
  have le := Finset.card_le_card sub
  rw [Nat.card_Ioo, Nat.sub_zero] at le
  exact (Finset.card_filter_le _ _).trans le

theorem in_range_of_queries {D : Data (User m) (Draw P m q h) P n}
    {A : Game.Player (User m) (Controller.Reply n (Reply (User m) P))}
    (queries : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) ≤ h)
    (ω : Coins (Draw P m q h) (Bits n)) (w : Nat → Bool) :
    InRange D A k w ω := by
  intro i hi _ _ _
  have bound := D.numbered.operation_le queries k ω w i hi
  have earlier := (earlier_adds D A k ω w hi).trans (show i-1 ≤ q by omega)
  exact ⟨(depth_materialize _ _).trans
    ((Nat.clog_mono_right _ (Nat.add_le_add_right earlier 2)).trans room), bound⟩

end Correct

variable {P : Suite} {n m q h : Nat} {K : Keys P}
    {A : Game.Player (User m) (Controller.Reply n (Reply (User m) P))}
    [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {S : Sources P Unit} {ε : ℝ≥0∞}

theorem failure_of_queries (hh : 0 < h) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (queries : Game.QueryBound A (q+1)) (room : Nat.clog 2 (q+2) ≤ h)
    (k : Nat) (w : Nat → Bool) :
    let D := (generate m q h hh K e).controller
    law (draws S m q h) (uniform n) {ω | ¬ (D.final A k w ω).Correct ∨
      (D.source.game.run A k w ω).autoWin = true} ≤
        (((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε :=
  Correct.failure hh v e fixed w
    (Filter.Eventually.of_forall fun ω ↦ Correct.in_range_of_queries queries room ω w)

end Proofs.BeeKEM.Security.Live.Wide
