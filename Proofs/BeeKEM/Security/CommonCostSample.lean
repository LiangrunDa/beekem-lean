module

public import Proofs.BeeKEM.Security.CommonCostDraw
public import Proofs.BeeKEM.Security.CommonCostCatalog
public import Proofs.BeeKEM.Security.LotteryCostRetrySample

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile

open MeasureTheory
open Cost (Tick)
open Lottery (Short)
open Lottery.AddressSampler (finite finite_prod finite_draw finite_preserving)
open Lottery.Retry.Compile (pack_value pack_steps independent independent_eq)

section Finite

variable {m q w L h b : Nat}

namespace Source

variable {C : Menu m q w} (V : Source C) (Lpos : 0 < L) (s : Fin (w^L))

def digit (i : Fin L) : Tick (Fin w) := ⟨finFunctionFinEquiv.symm s i,8⟩

theorem digit_value (i : Fin L) : (digit s i).value.val = s.val / w^i.val % w := rfl

def draw : Source (C.draw Lpos s) where
  build i :=
    let j := digit s i
    let out := V.build j.value
    ⟨out.value,out.steps+j.steps⟩
  correct _ := V.correct _

theorem draw_within (price : V.Within b) : (V.draw Lpos s).Within (b+8) :=
  fun _ ↦ Nat.add_le_add_right (price _) 8

end Source

namespace Selected

abbrev Random (w L q h : Nat) :=
  (Fin L → Fin w) × ((Fin L × Slot q) × Fin (2*h))

def address (x : Random w L q h) : Tick (Nat × Nat) :=
  let r := Lottery.Retry.Compile.pack x.1
  let j := finProdFinEquiv x.2.1
  let i := finProdFinEquiv (r.value,j)
  ⟨(i.val,x.2.2.val),r.steps+12⟩

def flatten (w L q h : Nat) :
    Random w L q h ≃ Fin (w^L*(L*(q+1))) × Fin (2*h) :=
  let inner := (Equiv.refl (Fin L → Fin w)).prodCongr
    (finProdFinEquiv.prodCongr (Equiv.refl (Fin (2*h))))
  let pair := (finFunctionFinEquiv.prodCongr (Equiv.refl (Fin (L*(q+1))))).trans finProdFinEquiv
  (inner.trans (Equiv.prodAssoc _ _ _).symm).trans (pair.prodCongr (Equiv.refl _))

theorem address_value (x : Random w L q h) :
    (address x).value = Prod.map Fin.val Fin.val (flatten w L q h x) := by
  simp only [address,pack_value]
  rfl

def samplePrice (w L : Nat) := 8 * Nat.clog 2 (w^L*L) + 2 + 12

theorem address_steps (x : Random w L q h) : (address x).steps ≤ samplePrice w L :=
  Nat.add_le_add_right (pack_steps _) 12

noncomputable def law (w L q h : Nat) : Measure (Random w L q h) :=
  (independent w L).prod (((finite (Fin L)).prod (finite (Slot q))).prod (finite (Fin (2*h))))

theorem law_eq : law w L q h = finite (Random w L q h) := by
  rw [law, independent_eq, finite_prod, finite_prod, finite_prod]

theorem address_law (hw : 0 < w) (hl : 0 < L) (hh : 0 < h) :
    MeasurePreserving (fun x ↦ (address x).value)
      (law w L q h) (Averaging.draw (w^L*(L*(q+1))) h) := by
  rw [law_eq]
  simp_rw [address_value]
  exact (finite_draw (by positivity : 0 < w^L*(L*(q+1))) hh).comp
    (finite_preserving (flatten w L q h))

theorem sample_event {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [SFinite μ]
    (hw : 0 < w) (hl : 0 < L) (hh : 0 < h)
    {F : (Nat × Nat) × Ω → Bool} (meas : Measurable F) :
    ((law w L q h).prod μ).real {x | F ((address x.1).value,x.2) = true} =
      ((Averaging.draw (w^L*(L*(q+1))) h).prod μ).real {x | F x = true} := by
  have : SFinite (law w L q h) := by rw [law_eq]; infer_instance
  exact ((address_law hw hl hh).prod (MeasurePreserving.id μ)).measureReal_preimage
    (meas (measurableSet_singleton true)).nullMeasurableSet

end Selected
end Finite

namespace Selected

variable {m q w L p b : Nat → Nat} {C : Catalog m q w} {use : Schedule m}

abbrev Seeds (w L : Nat → Nat) := ∀ z : Nat, Nat → Fin (w z ^ L z)
def count (w L q : Nat → Nat) := fun z ↦ w z ^ L z * (L z * (q z+1))

theorem seed_short (pw : Short w) (pl : PolyBound L) :
    Short (fun z ↦ w z ^ L z) :=
  Lottery.Retry.Compile.short_pow pw pl

theorem count_short (pw : Short w) (pl : PolyBound L) (pq : PolyBound q) :
    Short (count w L q) :=
  (seed_short pw pl).mul (Short.mul pl.clog_two (pq.add (PolyBound.const 1)).clog_two)

theorem sample_poly (pw : Short w) (pl : PolyBound L) :
    PolyBound (fun z ↦ samplePrice (w z) (L z)) :=
  let n := (seed_short pw pl).mul pl.clog_two
  (((PolyBound.const 8).mul n).add (PolyBound.const 2)).add (PolyBound.const 12)

variable (V : Builders C) (U : Readers use) (pos : ∀ z, 0 < L z) (s : Seeds w L)

def catalog (C : Catalog m q w) : Catalog m q L :=
  fun z k ↦ (C z k).draw (pos z) (s z k)

def builders : Builders (catalog pos s C) :=
  fun z k ↦ (V z k).draw (pos z) (s z k)

def engine := search (builders V pos s) U

theorem build (price : BuildTime V b) :
    BuildTime (builders V pos s) (fun z ↦ b z + 8) :=
  fun z k hk ↦ (V z k).draw_within _ _ (price z k hk)

theorem bounded (buildTime : BuildTime V b) (readTime : ReadTime U p) :
    Engine.Bounded (engine V U pos s) (price m q L (fun z ↦ b z+8) p) :=
  Compile.bounded _ _ (build V pos s buildTime) readTime

theorem cost (pm : PolyBound m) (pq : PolyBound q) (pl : PolyBound L)
    (pb : PolyBound b) (pp : PolyBound p) (buildTime : BuildTime V b) (readTime : ReadTime U p) :
    ∃ a, PolyBound a ∧ ∀ t : Seeds w L, Engine.Bounded (engine V U pos t) a :=
  ⟨_,price_poly pm pq pl (pb.add (PolyBound.const 8)) pp, fun t ↦ bounded V U pos t buildTime readTime⟩

end Selected

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Compile
