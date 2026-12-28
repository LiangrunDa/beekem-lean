module

public import Proofs.BeeKEM.Security.VaryRate
public import Proofs.BeeKEM.Security.GeneralWideRange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Varying

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

variable {K : Keys P} {e : P.SK ↪ Bits n} {hh : 0 < h}
    {A : Derived.Tagged P n m q} {k : Nat} {decode : Bits n → P.SK}
    (parse : Function.LeftInverse decode e) (fill : P.SK)
    (queries : ∀ t, Game.QueryBound (A t) (q+1))
    (room : Nat.clog 2 (q+2) < h)
    (never : ∀ t, NeverCompromise (A t))

include parse in
theorem root_eq (hh : 0 < h) (enc : P.DK → Bits n) {x : Draw P m q h}
    (v : Valid K x) (p : Public.Root (User m) P) (lt : p.tree.depth < h) :
    Derived.transform enc decode x p.op ((generate m q h hh K e).rootOutput x p) =
      FlexEnd.value hh enc (raw x) p := by
  simp only [Data.rootOutput, generate, Derived.transform_eq enc parse, tape, dite_eq_left lt,
    table, v.1, FlexEnd.value, FlexEnd.level, raw]

include parse queries room never

theorem real_view (hh : 0 < h) (k : Nat) (enc : P.DK → Bits n)
    {x : Draw P m q h} (v : Valid K x) :
    (generate m q h hh K e).derivedView (Derived.transform enc decode) (fun y ↦ A (Derived.tags y))
      k x = beginTree hh fill k A enc x := by
  let I := (generate m q h hh K e).publicInputs x
  have many := multi_range hh K e x k (queries (Derived.tags x)) room (never _)
  have eq := many.tree_eq (J := clip (stage hh fill x 0)) rfl
    (fun p ok ↦ (patch_eq hh fill p.author p.op p.tree v ok.1 ok.2.1.le ok.2.2.2).symm)
  rw [Data.derivedView, beginTree, ← eq]
  exact (I.tree_roots k many).fill_eq fun p ok ↦ root_eq parse hh enc v p ok.2.1

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem start {S : Sources P Unit} (v : Two.Consistent S K)
    (hh : 0 < h) (k : Nat) (enc : P.DK → Bits n) (pad : Bits n) (b : Bool) :
    Derived.rate hh K e enc decode S A k b = prob hh fill k A enc pad S 0 b := by
  let D := generate m q h hh K e
  let B := fun x : Draw P m q h ↦ A (Derived.tags x)
  let f : Transform (Draw P m q h) n := Derived.transform enc decode
  let μ := draws S m q h
  let ν := law μ (uniform n)
  have first : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
  have beginAt : Derived.rate hh K e enc decode S A k b =
      ν.real (Position.stage (D.derivedView f B k) (Game.Accept k true)
        (if b then 0 else q+1)) := by
    cases b
    · rw [Derived.rate, measureReal_def, measureReal_def]
      exact congrArg ENNReal.toReal (D.derived_last f B k μ (fun x ↦ queries (Derived.tags x)))
    · rw [Derived.rate, Data.derived_first]
      rfl
  rw [beginAt, prob_first]
  apply measureReal_congr
  refine (first.quasiMeasurePreserving.ae (valid S m q h v)).mono fun ω ok ↦ ?_
  simp only [Position.stage, Set.mem_ofPred_eq, D, B, f, real_view parse fill queries room never hh
    k enc ok]

end Proofs.BeeKEM.Security.Live.Wide.Varying
