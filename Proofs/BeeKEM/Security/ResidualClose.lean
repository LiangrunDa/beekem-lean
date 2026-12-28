module

public import Proofs.BeeKEM.Security.ResidualFinite

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Residual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h L : Nat}

abbrev Amount := Nat → Nat → ℝ

noncomputable def magnitude (p : Amount) (z k : Nat) : ℝ≥0∞ := ENNReal.ofReal |p z k|

def Close (p r : Amount) : Prop :=
  UniformSmall (magnitude (fun z k ↦ p z k - r z k))

namespace Close

variable {p r : Amount}

theorem symm (h : Close p r) : Close r p := by
  unfold Close at *
  refine h.mono fun z k _ ↦ ?_
  simp only [magnitude, abs_sub_comm, le_refl]

theorem transfer (h : Close p r) (small : UniformSmall (magnitude r)) :
    UniformSmall (magnitude p) := by
  unfold Close at h
  refine (h.add small).mono fun z k _ ↦ ?_
  simp only [magnitude, ← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [sub_add_cancel] using abs_add_le (p z k - r z k) (r z k)

theorem iff_small (h : Close p r) :
    UniformSmall (magnitude p) ↔ UniformSmall (magnitude r) :=
  ⟨h.symm.transfer, h.transfer⟩

end Close

variable (F : Plan m q L) (ok : Rule m) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n)

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
variable (S : Sources P Unit) (A : Derived.Tagged P n m q) (k : Nat)

noncomputable def missed (b : Bool) : ℝ :=
  rate ok (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) k (draws S m q h) b

theorem gap_le :
    |gap ok hh K e f S A k| ≤ max (missed ok hh K e f S A k true) (missed ok hh K e f S A k false) :=
  rate_bound ok (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) k (draws S m q h)

theorem missed_eq_zero (b : Bool)
    (full : ∀ᵐ x ∂draws S m q h, ∀ y,
      let D := generate m q h hh K e
      let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ b) (x,y))
      Game.Accept k true t → ok t = true) :
    missed ok hh K e f S A k b = 0 := by
  let D := generate m q h hh K e
  have fst : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  unfold missed rate
  rw [measureReal_def, show law (draws S m q h) (uniform n)
      (event ok D f (fun x ↦ A (Derived.tags x)) k b) = 0 from ?_, ENNReal.toReal_zero]
  apply measure_eq_zero_iff_ae_notMem.mpr
  exact (fst.quasiMeasurePreserving.ae full).mono fun w hw bad ↦
    (by decide : true ≠ false) ((hw w.2 bad.1).symm.trans bad.2)

end Proofs.BeeKEM.Security.Live.Wide.Select.Residual
