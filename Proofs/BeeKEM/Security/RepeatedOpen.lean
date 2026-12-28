module

public import Proofs.BeeKEM.Security.RepeatedExposure
public import Proofs.BeeKEM.Security.LiveOpenAuthor

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Repeated

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n q : Nat}

abbrev Active (q : Nat) := Slot q → Bool → Bool

def permittedPrograms (e : P.SK ↪ Bits n) (fill : P.SK)
    (A : Game.Player Bool (Pair.Response P n)) (k : Nat) (active : Active q) :
    Programs P n q := fun i u ↦
  if active i u then openReplay e u i fill A k else
    ⟨e, fill, fun _ _ _ _ ↦ none, verdict k⟩

def Covered (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (A : Game.Player Bool (Pair.Response P n)) (active : Active q) (x : Draw P q) : Prop :=
  ∀ (i : Slot q) (u : Bool), if active i u then Permits K e k A u i x
    else ∀ t, (generate q K e).targetAuthor A k i.val x t ≠ some u

variable {K : Keys P} {e : P.SK ↪ Bits n} {k : Nat} {A : Game.Player Bool (Pair.Response P n)}
    {tail : Fork.Tail P n} {active : Active q}

theorem open_correct (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (ω : Coins (Draw P q) (Bits n)) (w : Nat → Bool)
    (scope : Series.PolicyOpen tail) (queries : Game.QueryBound (Series.player tail) (q+1))
    (v : Valid K ω.1) (good : Good ω.1) :
    let D := (generate q K e).controller
    (D.final (Series.player tail) k w ω).Correct ∧
      (D.source.game.run (Series.player tail) k w ω).autoWin = false := by
  have many := Series.open_real_bounded (generate q K e) ω.1 k scope queries
  exact (generate q K e).open_correct k ω w
    (many.roots_mono (fun _ h ↦ peer_mem K e ω.1 h)) (good_root v good)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

theorem side_preserving (S : Sources P Unit) (i : Slot q) :
    MeasurePreserving (fun x : Sample P i ↦ x.1.2) ((source S q).inputs (width i)) (draws S q) := by
  have l : MeasurePreserving Prod.fst ((source S q).inputs (width i)) (S.root.prod (draws S q)) :=
    measurePreserving_fst
  exact measurePreserving_snd.comp l

variable {S : Sources P Unit} [Countable P.PK] [MeasurableSingletonClass P.PK]

theorem open_realizes (v : Two.Consistent S K) (fill : P.SK)
    (scope : ∀ᵐ x ∂draws S q, Covered K e k A active x) :
    Realizes S (permittedPrograms e fill A k active) K e A k := by
  intro i u
  have h := (overlay_preserving S u i v).quasiMeasurePreserving.ae ((valid S q v).and scope)
  have orig := (side_preserving S i).quasiMeasurePreserving.ae (valid S q v)
  cases on : active i u with
  | true =>
    simp only [permittedPrograms, on, ↓reduceIte]
    refine ⟨(h.and orig).mono fun x ok t ↦ ?_, verdict_iff k⟩
    have permits := ok.1.2 i u
    rw [on, ite_eq_left rfl] at permits
    exact open_select fill ok.1.1 ok.2 permits t
  | false =>
    simp only [permittedPrograms, on, Bool.false_eq_true, ↓reduceIte]
    refine ⟨h.mono fun x ok t ↦ ?_, verdict_iff k⟩
    have miss := ok.2 i u
    rw [on, ite_eq_right Bool.false_ne_true] at miss
    simp only [Data.authorSelect, ite_eq_right (miss _), Replay.selected, Option.map_none]

variable [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins] {ε : ℝ≥0∞}

theorem open_bound (v : Two.Consistent S K) (fill : P.SK) (queries : Game.QueryBound A (q+1))
    (scope : ∀ᵐ x ∂draws S q, Covered K e k A active x) :
    (generate q K e).controller.source.game.ki (law (draws S q) (uniform n)) A k ≤
      2 * ((q+1 : Nat) : ℝ) * cost S (permittedPrograms e fill A k active) :=
  reduce v (open_realizes v fill scope) queries

theorem open_failure (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (scope : Series.PolicyOpen tail) (queries : Game.QueryBound (Series.player tail) (q+1))
    (k : Nat) (w : Nat → Bool) :
    let D := (generate q K e).controller
    let B := Series.player tail
    law (draws S q) (uniform n) {ω | ¬ (D.final B k w ω).Correct ∨
      (D.source.game.run B k w ω).autoWin = true} ≤
        (((q+1) * (q+4) : Nat) : ℝ≥0∞) * ε := by
  have left : MeasurePreserving Prod.fst (law (draws S q) (uniform n)) (draws S q) :=
    measurePreserving_fst
  have le := bad_le v fixed q
  rw [← left.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet] at le
  refine le_trans (measure_mono_ae ?_) le
  refine (left.quasiMeasurePreserving.ae (valid S q v)).mono fun ω valid bad good ↦ ?_
  have h := open_correct K e k ω w scope queries valid good
  exact bad.elim (fun hn ↦ hn h.1) (fun he ↦ Bool.false_ne_true (h.2.symm.trans he))

end Proofs.BeeKEM.Security.Live.Repeated
