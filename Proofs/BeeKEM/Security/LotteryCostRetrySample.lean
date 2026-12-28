module

public import Proofs.BeeKEM.Security.LotteryCostRetryDigits

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile

open Cost (Tick)
open MeasureTheory
open AddressSampler (finite finite_prod finite_draw finite_preserving)

variable {Q w L h : Nat}

abbrev Tape (Q w L h : Nat) := ((Fin Q × ((Fin L → Fin w) × Fin L)) × Fin Q) × Fin (2*h)

def flatten (Q w L h : Nat) : Tape Q w L h ≃ Fin (Q*(w^L*L)*Q) × Fin (2*h) :=
  let mid := (finFunctionFinEquiv.prodCongr (Equiv.refl (Fin L))).trans finProdFinEquiv
  let a := ((Equiv.refl (Fin Q)).prodCongr mid).trans finProdFinEquiv
  ((a.prodCongr (Equiv.refl (Fin Q))).trans finProdFinEquiv).prodCongr (Equiv.refl _)

def sample (x : Tape Q w L h) : Tick (Nat × Nat) :=
  let r := pack x.1.1.2.1
  let c := finProdFinEquiv (r.value, x.1.1.2.2)
  let a := finProdFinEquiv (x.1.1.1, c)
  let b := finProdFinEquiv (a, x.1.2)
  ⟨(b.val, x.2.val), r.steps + 14⟩

theorem sample_value (x : Tape Q w L h) :
    (sample x).value = Prod.map Fin.val Fin.val (flatten Q w L h x) := by
  simp only [sample, pack_value]
  rfl

theorem sample_steps (x : Tape Q w L h) :
    (sample x).steps ≤ 8 * Nat.clog 2 (w^L * L) + 16 :=
  Nat.add_le_add_right (pack_steps x.1.1.2.1) 14

noncomputable def tapeLaw (Q w L h : Nat) : Measure (Tape Q w L h) :=
  (((finite (Fin Q)).prod ((independent w L).prod (finite (Fin L)))).prod (finite (Fin Q))).prod
    (finite (Fin (2*h)))

theorem tapeLaw_eq : tapeLaw Q w L h = finite (Tape Q w L h) := by
  rw [tapeLaw, independent_eq, finite_prod, finite_prod, finite_prod, finite_prod]

theorem sample_law (hq : 0 < Q) (hw : 0 < w) (hl : 0 < L) (hh : 0 < h) :
    MeasurePreserving (fun x ↦ (sample x).value)
      (tapeLaw Q w L h) (Averaging.draw (Q*(w^L*L)*Q) h) := by
  rw [tapeLaw_eq]
  simp_rw [sample_value]
  exact (finite_draw (by positivity : 0 < Q*(w^L*L)*Q) hh).comp
    (finite_preserving (flatten Q w L h))

theorem sample_event {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (hq : 0 < Q) (hw : 0 < w) (hl : 0 < L) (hh : 0 < h)
    {f : (Nat × Nat) × Ω → Bool} (meas : Measurable f) :
    ((tapeLaw Q w L h).prod μ).real {x | f ((sample x.1).value, x.2) = true} =
      ((Averaging.draw (Q*(w^L*L)*Q) h).prod μ).real {x | f x = true} := by
  have : SFinite (tapeLaw Q w L h) := by rw [tapeLaw_eq]; infer_instance
  exact ((sample_law hq hw hl hh).prod (MeasurePreserving.id μ)).measureReal_preimage
    (meas (measurableSet_singleton true)).nullMeasurableSet

theorem sample_poly {a w : Nat → Nat} (pw : Short w) (pa : PolyBound a) :
    PolyBound (fun z ↦ 8 * Nat.clog 2 (w z ^ length a z * length a z) + 16) :=
  AddressSampler.sample_poly (short_address pw pa)

theorem trials_law {m q w a : Nat → Nat} (C : Meter.Menus m q w)
    (pos : ∀ z, 0 < a z) (z : Nat) (hh : 0 < h) :
    MeasurePreserving (fun x ↦ (sample x).value)
      (tapeLaw (budget q z) (w z) (length a z) h)
      (Averaging.draw (groupedCount (budget q) (scaleSize (space w a) (length a)) z) h) :=
  sample_law (Nat.succ_pos _) (lt_of_le_of_lt (Nat.zero_le _) (C z 0).fallback.isLt)
    (Nat.mul_pos (pos z) (Nat.succ_pos z)) hh

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Retry.Compile
