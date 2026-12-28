module

public import Proofs.BeeKEM.Crypto
public import Proofs.BeeKEM.Security.Hybrid
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Real

@[expose] public section

namespace Proofs.BeeKEM.Security.Batch

open MeasureTheory

variable {P : Suite} {W : Type} {r : Nat}

structure Public (P : Suite) (r : Nat) where
  focus : P.PK
  peer : Fin r → P.PK

abbrev Pair (P : Suite) := P.PK × P.SK

abbrev Tape (P : Suite) (W : Type) (r : Nat) :=
  W × (Pair P × (Fin r → Pair P)) × (Fin r → P.DK) × (Fin r → P.Coins)

def view (t : Tape P W r) : Public P r := ⟨t.2.1.1.1, fun i ↦ (t.2.1.2 i).1⟩

def derived (t : Tape P W r) (b : Bool) : Fin r → P.DK :=
  if b then fun i ↦ P.share ((view t).peer i) t.2.1.1.2 else t.2.2.1

section Law

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
  [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
  (ρ : Measure W) (kg : Measure (Pair P)) (dk : Measure P.DK) (enc : Measure P.Coins)

noncomputable def law (r : Nat) : Measure (Tape P W r) :=
  ρ.prod ((kg.prod (Measure.pi fun _ : Fin r ↦ kg)).prod
    ((Measure.pi fun _ : Fin r ↦ dk).prod (Measure.pi fun _ : Fin r ↦ enc)))

variable [IsProbabilityMeasure ρ] [IsProbabilityMeasure kg] [IsProbabilityMeasure dk]
  [IsProbabilityMeasure enc]

instance (r : Nat) : IsProbabilityMeasure (law (P := P) ρ kg dk enc r) := by
  unfold law
  infer_instance

omit [IsProbabilityMeasure ρ] in
theorem law_rect (s : Set W) (a : Set (Pair P)) (b : Fin r → Set (Pair P))
    (d : Fin r → Set P.DK) (e : Fin r → Set P.Coins) :
    law (P := P) ρ kg dk enc r
      (s ×ˢ (a ×ˢ Set.univ.pi b) ×ˢ Set.univ.pi d ×ˢ Set.univ.pi e) =
      ρ s * ((kg a * ∏ i, kg (b i)) * ((∏ i, dk (d i)) * ∏ i, enc (e i))) := by
  simp only [law, Measure.prod_prod, Measure.pi_pi]

end Law

def encrypt (d : Fin r → P.DK) (m : P.SK) (coins : Fin r → P.Coins) : Fin r → P.CT :=
  fun i ↦ P.enc (d i) m (coins i)

def Public.pack (p : Public P r) (pk : P.PK) (ct : Fin r → P.CT) : Version P :=
  ⟨pk, p.focus, List.ofFn fun i ↦ (p.peer i, ct i)⟩

theorem pack_wrap (a : P.PK) (sa : P.SK) (b : P.PK) (sb : P.SK)
    (peers : List P.PK) (coins : P.PK → P.Coins) :
    (Public.mk (P := P) a peers.get).pack b
      (encrypt (P := P) (fun i ↦ P.share (peers.get i) sa) sb (fun i ↦ coins (peers.get i))) =
        Version.wrap a sa b sb peers coins := by
  unfold Public.pack encrypt Version.wrap
  congr 1
  exact List.ofFn_getElem_eq_map peers (fun q ↦ (q, P.enc (P.share q sa) sb (coins q)))

structure HKR (P : Suite) (W : Type) where
  count : Nat
  finish : W → Public P count → (Fin count → P.Coins) → (Fin count → P.DK) → Bool

structure CPA (P : Suite) (W : Type) where
  count : Nat
  choose : W → Public P count → Bool → P.SK
  finish : W → Public P count → (Fin count → P.CT) → Bool

def CPA.EqualLength (D : CPA P W) (length : P.SK → Nat) : Prop :=
  ∀ w x, length (D.choose w x true) = length (D.choose w x false)

def HKR.run (B : HKR P W) (b : Bool) (t : Tape P W B.count) : Bool :=
  B.finish t.1 (view t) t.2.2.2 (derived t b)

def CPA.run (C : CPA P W) (b : Bool) (t : Tape P W C.count) : Bool :=
  C.finish t.1 (view t) (encrypt (P := P) t.2.2.1 (C.choose t.1 (view t) b) t.2.2.2)

structure Context (P : Suite) (W : Type) where
  count : Nat
  parent : W → Public P count → P.PK
  message : W → Public P count → Bool → P.SK
  observe : W → Public P count → Version P → Bool

namespace Context

variable (D : Context P W)

def version (key msg : Bool) (t : Tape P W D.count) : Version P :=
  (view t).pack (D.parent t.1 (view t))
    (encrypt (P := P) (derived t key) (D.message t.1 (view t) msg) t.2.2.2)

def accept (key msg : Bool) (t : Tape P W D.count) : Bool :=
  D.observe t.1 (view t) (D.version key msg t)

def nike (m : Bool) : HKR P W where
  count := D.count
  finish w p coins keys :=
    D.observe w p (p.pack (D.parent w p) (encrypt (P := P) keys (D.message w p m) coins))

def se : CPA P W where
  count := D.count
  choose := D.message
  finish w p ct := D.observe w p (p.pack (D.parent w p) ct)

theorem nike_run (k m : Bool) (t : Tape P W D.count) :
    (D.nike m).run k t = D.accept k m t := rfl

theorem se_run (m : Bool) (t : Tape P W D.count) :
    D.se.run m t = D.accept false m t := rfl

theorem se_length (len : P.SK → Nat)
    (same : ∀ w p, len (D.message w p true) = len (D.message w p false)) :
    D.se.EqualLength len := same

end Context

section Outcomes

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
  [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
  (μ : ∀ r, Measure (Tape P W r))

noncomputable def hkr (B : HKR P W) (b : Bool) : ℝ :=
  (μ B.count).real {t | B.run b t = true}

noncomputable def cpa (C : CPA P W) (b : Bool) : ℝ :=
  (μ C.count).real {t | C.run b t = true}

noncomputable def outcome (D : Context P W) (k m : Bool) : ℝ :=
  (μ D.count).real {t | D.accept k m t = true}

theorem hkr_eq (D : Context P W) (k m : Bool) :
    hkr μ (D.nike m) k = outcome μ D k m := rfl

theorem cpa_eq (D : Context P W) (m : Bool) :
    cpa μ D.se m = outcome μ D false m := rfl

theorem layer_identity (D : Context P W) :
    outcome μ D true true - outcome μ D true false =
      (hkr μ (D.nike true) true - hkr μ (D.nike true) false) +
      (cpa μ D.se true - cpa μ D.se false) -
      (hkr μ (D.nike false) true - hkr μ (D.nike false) false) := by
  simp only [hkr_eq, cpa_eq]
  ring

theorem layer_bound (D : Context P W) :
    |outcome μ D true true - outcome μ D true false| ≤
      Hybrid.gap (hkr μ) (D.nike true) + Hybrid.gap (cpa μ) D.se +
        Hybrid.gap (hkr μ) (D.nike false) := by
  rw [layer_identity]
  exact (abs_sub _ _).trans (add_le_add (abs_add_le _ _) le_rfl)

end Outcomes
end Proofs.BeeKEM.Security.Batch
