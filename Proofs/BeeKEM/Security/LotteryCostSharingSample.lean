module

public import Proofs.BeeKEM.Security.LotteryCostSharingEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing.Compile

open MeasureTheory IdealSecret
open Cost (Tick)
open AddressSampler (rank encode encode_steps encode_value finite finite_prod finite_draw
  finite_preserving)

variable {Q L w h : Nat}

abbrev Tape (Q L w h : Nat) := ((Fin Q × (Fin L × Bits w)) × Fin Q) × Fin (2*h)

def pair (Q L w h : Nat) : Tape Q L w h ≃ Fin (Q*(L*2^w)*Q) × Fin (2*h) :=
  let bits := ((Equiv.refl (Fin L)).prodCongr (rank w)).trans finProdFinEquiv
  let left := ((Equiv.refl (Fin Q)).prodCongr bits).trans finProdFinEquiv
  ((left.prodCongr (Equiv.refl (Fin Q))).trans finProdFinEquiv).prodCongr (Equiv.refl _)

def sample (x : Tape Q L w h) : Tick (Nat × Nat) :=
  let r := encode x.1.1.2.2
  let c := finProdFinEquiv (x.1.1.2.1, r.value)
  let a := finProdFinEquiv (x.1.1.1, c)
  let b := finProdFinEquiv (a, x.1.2)
  ⟨(b.val, x.2.val), r.steps + 14⟩

theorem sample_value (x : Tape Q L w h) :
    (sample x).value = Prod.map Fin.val Fin.val (pair Q L w h x) := by
  simp only [sample, encode_value]
  rfl

theorem sample_steps (x : Tape Q L w h) :
    (sample x).steps ≤ 8 * Nat.clog 2 (L * 2^w) + 16 := by
  have pos : 1 ≤ L := Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt x.1.1.2.1.isLt)
  have le : 2^w ≤ L*2^w := by simpa only [one_mul] using Nat.mul_le_mul_right (2^w) pos
  have cap := Nat.clog_mono_right 2 le
  rw [Nat.clog_pow 2 w (by decide)] at cap
  simp only [sample, encode_steps]
  omega

noncomputable def tapeLaw (Q L w h : Nat) : Measure (Tape Q L w h) :=
  (((finite (Fin Q)).prod ((finite (Fin L)).prod (uniform w))).prod (finite (Fin Q))).prod
    (finite (Fin (2*h)))

theorem tapeLaw_eq : tapeLaw Q L w h = finite (Tape Q L w h) := by
  change (((finite (Fin Q)).prod ((finite (Fin L)).prod (finite (Bits w)))).prod
    (finite (Fin Q))).prod (finite (Fin (2*h))) = _
  rw [finite_prod, finite_prod, finite_prod, finite_prod]

theorem sample_law (hq : 0 < Q) (hl : 0 < L) (hh : 0 < h) :
    MeasurePreserving (fun x ↦ (sample x).value)
      (tapeLaw Q L w h) (Averaging.draw (Q*(L*2^w)*Q) h) := by
  rw [tapeLaw_eq]
  simp_rw [sample_value]
  exact (finite_draw (by positivity : 0 < Q*(L*2^w)*Q) hh).comp
    (finite_preserving (pair Q L w h))

theorem sample_event {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (hq : 0 < Q) (hl : 0 < L) (hh : 0 < h)
    {f : (Nat × Nat) × Ω → Bool} (meas : Measurable f) :
    ((tapeLaw Q L w h).prod μ).real {x | f ((sample x.1).value, x.2) = true} =
      ((Averaging.draw (Q*(L*2^w)*Q) h).prod μ).real {x | f x = true} := by
  have : SFinite (tapeLaw Q L w h) := by rw [tapeLaw_eq]; infer_instance
  exact ((sample_law hq hl hh).prod (MeasurePreserving.id μ)).measureReal_preimage
    (meas (measurableSet_singleton true)).nullMeasurableSet

theorem empty_draw (empty : Q = 0 ∨ L = 0 ∨ h = 0) :
    Averaging.draw (Q*(L*2^w)*Q) h = Measure.dirac (0,0) := by
  have zero : Q*(L*2^w)*Q = 0 ∨ h = 0 := by
    rcases empty with rfl | rfl | rfl <;> simp
  refine Measure.ext_of_singleton fun a ↦ ?_
  rw [Averaging.draw, Averaging.sites, ite_eq_left zero]
  simp [Set.indicator, eq_comm]

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Sharing.Compile
