module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingAgreementBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling

open IdealSecret Wide MeasureTheory Batch.Path
open Oracle.RandomBits
open scoped ENNReal

namespace TableCheck

variable {P : Suite} {n m q h : Nat}

def check (e : P.SK ↪ Bits n) (a : Trial P) : Bool :=
  decide ((P.dec a.key (P.enc a.key a.msg a.coins)).map e = some (e a.msg))

theorem check_iff (e : P.SK ↪ Bits n) (a : Trial P) : check e a = true ↔ a.ok := by
  simp only [check,Trial.ok,decide_eq_true_eq]
  cases P.dec a.key (P.enc a.key a.msg a.coins) <;> simp

abbrev size (m q h : Nat) := (q+1)*h*Wide.count m q h

def index (m q h : Nat) :
    (Wide.Slot q × Fin h) × Address m q h ≃ Fin (size m q h) :=
  (Equiv.prodCongr finProdFinEquiv (Wide.code m q h)).trans finProdFinEquiv

def trials (x : Draw P m q h) : List (Trial P) :=
  List.ofFn fun j : Fin (size m q h) ↦
    let a := (index m q h).symm j
    Wide.Correct.check x a.1.1 a.1.2 (Wide.limit a.1.1 a.2)

theorem length (x : Draw P m q h) : (trials x).length = size m q h :=
  List.length_ofFn

def verify (e : P.SK ↪ Bits n) (x : Draw P m q h) := (trials x).all (check e)

theorem verify_iff (e : P.SK ↪ Bits n) (x : Draw P m q h) :
    verify e x = true ↔ Wide.Correct.Good x := by
  rw [verify,List.all_eq_true]
  constructor
  · intro ok i l a old
    apply (check_iff e _).mp
    apply ok
    exact List.mem_ofFn.mpr ⟨index m q h ((i,l),a),by
      simp only [Equiv.symm_apply_apply, limit_of_old i old]⟩
  intro good a mem
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
  exact (check_iff e _).mpr (good _ _ _ (limit_old _ _))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.Coins]
    {S : Sources P Unit}

theorem failure (e : P.SK ↪ Bits n) (root : RoundTrip.Marginal S) (m q h : Nat) :
    draws S m q h {x | verify e x = false} ≤ (size m q h : ℝ≥0∞) * RoundTrip.actualError S := by
  refine le_trans (measure_mono ?_) (RoundTrip.bad root m q h)
  exact fun x rejected ok ↦ Bool.false_ne_true (rejected.symm.trans ((verify_iff e x).mpr ok))

end TableCheck

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling
