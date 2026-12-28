module

public import Proofs.BeeKEM.Security.WideCorrectLaw
public import Proofs.BeeKEM.Security.WideCorrectPeers
public import Proofs.BeeKEM.Security.LiveOpenCalls

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h k : Nat} {K : Keys P} {e : P.SK ↪ Bits n}
    {A : Game.Player (User m) (Controller.Reply n (Reply (User m) P))}

namespace Correct

def InRange (D : Data (User m) (Draw P m q h) P n)
    (A : Game.Player (User m) (Controller.Reply n (Reply (User m) P)))
    (k : Nat) (w : Nat → Bool) (ω : Coins (Draw P m q h) (Bits n)) : Prop :=
  let y := D.controller.final A k w ω
  ∀ i ∈ y.seen, ∀ u τ, y.ops i = .update u τ →
    (y.net.materialize (y.net.dag.past i)).depth ≤ h ∧ i ≤ q+1

variable {ω : Coins (Draw P m q h) (Bits n)} {w : Nat → Bool}

theorem in_range {D : Data (User m) (Draw P m q h) P n}
    {give : User m → P.PK → Prop} (queries : Game.QueryBound A (q+1))
    (scope : (D.publicInputs ω.1).OpenMulti k A (fun p ↦ p.tree.depth ≤ h) give) :
    InRange D A k w ω := by
  intro i hi u τ up
  exact (D.open_update k ω w (scope.bounded queries) hi up).1

theorem correct (hh : 0 < h) (valid : Valid K ω.1) (good : Good ω.1)
    (bounded : InRange (generate m q h hh K e) A k w ω) :
    let D := (generate m q h hh K e).controller
    (D.final A k w ω).Correct ∧ (D.source.game.run A k w ω).autoWin = false := by
  let D := generate m q h hh K e
  let y := D.controller.final A k w ω
  apply D.final_correct
  intro c hc
  obtain ⟨i, mem, call⟩ := List.mem_flatMap.mp hc
  have hi : i ∈ y.seen := (Finset.mem_sort _).mp mem
  change c ∈ (y.ops i).checks y.keys (y.net.materialize (y.net.dag.past i)) at call
  cases eq : y.ops i with
  | update u τ =>
    obtain ⟨height, bound⟩ := bounded i hi u τ eq
    have src := D.final_peer_sources k ω w A hi eq
    have keys : y.keys = K := (D.final_sourced k ω w A).1
    rw [eq, D.final_tape k ω w A hi eq, keys] at call
    exact good_root hh valid good src (materialize_fits _ _).perfect height bound c call
  | _ => simp [eq, Action.checks] at call

end Correct

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {S : Sources P Unit} {ε : ℝ≥0∞}

theorem Correct.failure (hh : 0 < h) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (w : Nat → Bool) (scope : ∀ᵐ ω ∂law (draws S m q h) (uniform n),
      InRange (generate m q h hh K e) A k w ω) :
    let D := (generate m q h hh K e).controller
    law (draws S m q h) (uniform n) {ω | ¬ (D.final A k w ω).Correct ∨
      (D.source.game.run A k w ω).autoWin = true} ≤
        (((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε := by
  have left : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  have le := bad_le fixed m q h
  rw [← left.measure_preimage (Set.to_countable _).measurableSet.nullMeasurableSet] at le
  refine le_trans (measure_mono_ae ?_) le
  refine ((left.quasiMeasurePreserving.ae (valid S m q h v)).and scope).mono fun ω h bad good ↦ ?_
  have ok := correct hh h.1 good h.2
  exact bad.elim (fun hn ↦ hn ok.1) (fun he ↦ Bool.false_ne_true (ok.2.symm.trans he))

theorem open_failure (hh : 0 < h) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (queries : Game.QueryBound A (q+1))
    (scope : ∀ᵐ x ∂draws S m q h,
      ((generate m q h hh K e).publicInputs x).OpenMulti k A
        (fun p ↦ p.tree.depth ≤ h) (fun _ _ ↦ True)) (w : Nat → Bool) :
    let D := (generate m q h hh K e).controller
    law (draws S m q h) (uniform n) {ω | ¬ (D.final A k w ω).Correct ∨
      (D.source.game.run A k w ω).autoWin = true} ≤
        (((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε := by
  have left : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  exact Correct.failure hh v e fixed w ((left.quasiMeasurePreserving.ae scope).mono
    fun _ h ↦ Correct.in_range queries h)

theorem failure_le (hh : 0 < h) (v : Two.Consistent S K) (e : P.SK ↪ Bits n)
    (fixed : FixedMessageCorrect P (OneSession.Joint.actualLaw S.pairs S.coins) ε)
    (queries : Game.QueryBound A (q+1))
    (scope : ∀ᵐ x ∂draws S m q h,
      ((generate m q h hh K e).publicInputs x).Multi k A (fun p ↦ p.tree.depth = h))
    (w : Nat → Bool) :
    let D := (generate m q h hh K e).controller
    law (draws S m q h) (uniform n) {ω | ¬ (D.final A k w ω).Correct ∨
      (D.source.game.run A k w ω).autoWin = true} ≤
        (((q+1) * h * count m q h : Nat) : ℝ≥0∞) * ε :=
  open_failure hh v e fixed queries (scope.mono fun _ h ↦
    (h.mono (fun _ eq ↦ eq.le)).open_of _) w

end Proofs.BeeKEM.Security.Live.Wide
