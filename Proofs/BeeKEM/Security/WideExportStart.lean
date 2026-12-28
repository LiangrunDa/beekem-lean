module

public import Proofs.BeeKEM.Security.WideExportWhole
public import Proofs.BeeKEM.Security.WideExportFresh

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Derived

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {K : Keys P} {e : P.SK ↪ Bits n} {hh : 0 < h} {A : Tagged P n m q} {k : Nat}
    {enc : P.DK → Bits n} {decode : Bits n → P.SK}
    (parse : Function.LeftInverse decode e) (fill : P.SK)
    (queries : ∀ t, Game.QueryBound (A t) (q+1))

include parse queries in
theorem view_start {x : Draw P m q h} (enc : P.DK → Bits n)
    (v : Valid K x) (height : Height hh K e (A (tags x)) k x) :
    (generate m q h hh K e).derivedView (transform enc decode) (fun y ↦ A (tags y)) k x =
      decision hh fill k A enc 0 x := by
  let I := (generate m q h hh K e).publicInputs x
  have many := supported height (queries _)
  have eq := many.tree_eq (J := stage hh fill x 0) rfl (honest_patch hh e fill v)
  rw [Data.derivedView, decision, ← eq]
  apply (I.tree_roots k many).fill_eq
  intro p ok
  rw [honest_value hh e v p ok, values, transform_eq enc parse]
  rfl

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

noncomputable def rate (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (decode : Bits n → P.SK) (S : Sources P Unit)
    (A : Tagged P n m q) (k : Nat) (b : Bool) : ℝ :=
  (law (draws S m q h) (uniform n)).real ((generate m q h hh K e).derivedEvent
    (transform enc decode) (fun x ↦ A (tags x)) k b)

noncomputable def ki (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (enc : P.DK → Bits n) (decode : Bits n → P.SK) (S : Sources P Unit)
    (A : Tagged P n m q) (k : Nat) : ℝ :=
  |diff (rate hh K e enc decode S A k)|

variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]
variable {S : Sources P Unit} (v : Two.Consistent S K)
    (height : ∀ᵐ x ∂draws S m q h, Height hh K e (A (tags x)) k x)

include parse queries v height

theorem rate_start (enc : P.DK → Bits n) (b : Bool) :
    rate hh K e enc decode S A k b = prob hh e fill k A enc S 0 b := by
  let D := generate m q h hh K e
  let B := fun x : Draw P m q h ↦ A (tags x)
  let f : Transform (Draw P m q h) n := transform enc decode
  let μ := draws S m q h
  let ν := law μ (uniform n)
  have first : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have beginAt : rate hh K e enc decode S A k b =
      ν.real (Position.stage (D.derivedView f B k) (Game.Accept k true)
        (if b then 0 else q+1)) := by
    cases b
    · rw [rate, measureReal_def, measureReal_def]
      exact congrArg ENNReal.toReal (D.derived_last f B k μ (fun x ↦ queries (tags x)))
    · rw [rate, Data.derived_first]
      rfl
  rw [beginAt, prob_stage]
  apply measureReal_congr
  have ae := first.quasiMeasurePreserving.ae ((valid S m q h v).and height)
  refine ae.mono fun ω ok ↦ ?_
  simp only [Position.stage, Set.mem_ofPred_eq, D, B, f,
    view_start parse fill queries enc ok.1 ok.2]

theorem start (enc : P.DK → Bits n) :
    ki hh K e enc decode S A k = |diff (prob hh e fill k A enc S 0)| := by
  rw [ki, funext (rate_start parse fill queries v height enc)]

end Proofs.BeeKEM.Security.Live.Wide.Derived
