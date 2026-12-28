module

public import Proofs.BeeKEM.Security.OneObservation
public import Proofs.BeeKEM.Security.ActivePayload

@[expose] public section

namespace Proofs.BeeKEM.Security.OneSession

open MeasureTheory IdealSecret SingleChallenge

variable {Ω Ξ : Type} {P : Suite} {n : Nat}

structure Codec (P : Suite) (n : Nat) where
  decode : Bits n ↪ P.SK
  length : P.SK → Nat
  fixed : ∀ x, length (decode x) = n

abbrev PublicKeys (P : Suite) := P.PK × P.PK
abbrev Raw (P : Suite) (n : Nat) := Batch.Tape P (Bits n × PublicKeys P) 1

namespace Codec

variable (C : Codec P n)

def program (A : Player P n) (c k : Nat) : Batch.Payload P (PublicKeys P) n where
  count := 1
  encode := C.decode
  length := C.length
  fixed := C.fixed
  parent w _ := w.2
  observe w _ v z := observe A c k w.1 v z

def broadcast (t : Raw P n) : Version P :=
  (Batch.view t).pack t.1.2.2
    (Batch.encrypt (P := P) (Batch.derived t true) (C.decode t.1.1) t.2.2.2)

theorem run (A : Player P n) (c k : Nat) (b : Bool) (f : Ξ → Raw P n)
    (ω : Coins Ξ (Bits n)) :
    (C.program A c k).run b (Batch.Payload.lift f 0 ω) =
      observe A c k (f ω.1).1.2.1 (C.broadcast (f ω.1))
        (if b then (f ω.1).1.1 else ω.2 0) := rfl

end Codec

namespace Data

variable (D : Data Ω P n) (C : Codec P n)

def Agrees (x : Ω) (t : Raw P n) : Prop :=
  D.initial x = t.1.2.1 ∧ D.version x = C.broadcast t ∧ D.secret x = t.1.1

def extract (ideal : Ω → P.DK) (x : Ω) : Raw P n :=
  (D.layer x).inputs (D.secret x, D.initial x, (D.tape x).key 1)
    (D.keys x).sk (fun _ ↦ ideal x)

theorem agrees_extract (codec : Function.LeftInverse C.decode D.encode)
    (ideal : Ω → P.DK) (x : Ω) : D.Agrees C x (D.extract ideal x) := by
  refine ⟨rfl, ?_, rfl⟩
  unfold Codec.broadcast
  change D.version x = (Batch.view (D.extract ideal x)).pack ((D.tape x).key 1)
    (Batch.encrypt (P := P) (Batch.derived (D.extract ideal x) true)
      (C.decode (D.encode ((D.keys x).sk ((D.tape x).key 1)))) (D.extract ideal x).2.2.2)
  rw [codec _]
  rfl

variable [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]
    [MeasurableSpace Ξ] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    {μ : Measure Ω} {γ : Measure Ξ} {ρ : Measure (PublicKeys P)} {kg : Measure (Batch.Pair P)}
    {dk : Measure P.DK} {enc : Measure P.Coins}
    [IsProbabilityMeasure μ] [IsProbabilityMeasure γ] [IsProbabilityMeasure ρ]
    [IsProbabilityMeasure kg] [IsProbabilityMeasure dk] [IsProbabilityMeasure enc]
    {f : Ξ → Ω} {g : Ξ → Raw P n} {bad : Set Ξ}
    {A : Player P n} {c k l : Nat}

omit [IsProbabilityMeasure μ] in
theorem event_gap (A : Player P n) (c k : Nat) (b : Bool)
    (left : MeasurePreserving f γ μ)
    (right : MeasurePreserving g γ (Batch.law (P := P) ((uniform n).prod ρ) kg dk enc 1))
    (good : ∀ᵐ x ∂γ, x ∉ bad → D.Agrees C (f x) (g x)) :
    let ν := Batch.Payload.tapes P n ρ kg dk enc
    |(μ.prod (uniform n)).real (D.event A c k b) -
      (ν 1).real ((C.program A c k).event b)| ≤ γ.real bad := by
  let σ := law γ (uniform n)
  have L : MeasurePreserving (fun x : Coins Ξ (Bits n) ↦ (f x.1, x.2 0))
      σ (μ.prod (uniform n)) :=
    left.prod (measurePreserving_eval_infinitePi (fun _ : Nat ↦ uniform n) 0)
  have R := Batch.Payload.lift_preserving right 0
  let E := bad ×ˢ (Set.univ : Set (Nat → Bits n))
  have size : σ.real E = γ.real bad := by simp [σ, E, law, measureReal_def]
  have agree : ∀ᵐ ω ∂σ, ω ∉ E → ((f ω.1, ω.2 0) ∈ D.event A c k b ↔
      Batch.Payload.lift g 0 ω ∈ (C.program A c k).event b) := by
    have first : MeasurePreserving Prod.fst σ γ := measurePreserving_fst
    apply (first.quasiMeasurePreserving.ae good).mono
    intro ω h outside
    obtain ⟨initial, vers, sec⟩ := h (fun inside ↦ outside ⟨inside, trivial⟩)
    change observe A c k (D.initial (f ω.1)) (D.version (f ω.1))
        (if b then D.secret (f ω.1) else ω.2 0) = true ↔
      (C.program A c k).run b (Batch.Payload.lift g 0 ω) = true
    rw [C.run, initial, vers, sec]
  rw [← size]
  exact ReplayCoupling.measureReal_gap_le L R (Set.to_countable _).measurableSet
    (Set.to_countable _).measurableSet agree

theorem bound (budget : D.controller.source.game.Budget A c l) (hk : 1 ≤ k)
    (left : MeasurePreserving f γ μ)
    (right : MeasurePreserving g γ (Batch.law (P := P) ((uniform n).prod ρ) kg dk enc 1))
    (good : ∀ᵐ x ∂γ, x ∉ bad → D.Agrees C (f x) (g x)) :
    let ν := Batch.Payload.tapes P n ρ kg dk enc
    let B := (C.program A c k).context
    D.controller.source.game.ki (law μ (uniform n)) A k ≤
      Hybrid.gap (Batch.hkr ν) (B.nike true) + Hybrid.gap (Batch.cpa ν) B.se +
        Hybrid.gap (Batch.hkr ν) (B.nike false) + 2 * γ.real bad := by
  let ν := Batch.Payload.tapes P n ρ kg dk enc
  let p := fun b ↦ (μ.prod (uniform n)).real (D.event A c k b)
  let q := fun b ↦ (ν 1).real ((C.program A c k).event b)
  have delta (b : Bool) : |p b - q b| ≤ γ.real bad := D.event_gap C A c k b left right good
  rw [D.ki_eq A c k μ budget hk]
  calc
    _ ≤ |p true - q true| + |q true - p false| := abs_sub_le _ _ _
    _ ≤ γ.real bad + (|q true - q false| + γ.real bad) :=
      add_le_add (delta true) ((abs_sub_le _ (q false) _).trans
        (add_le_add le_rfl ((abs_sub_comm _ _).trans_le (delta false))))
    _ = |q true - q false| + 2 * γ.real bad := by ring
    _ ≤ _ := add_le_add ((C.program A c k).bound_discrete ρ kg dk enc) le_rfl

theorem bound_of_law (budget : D.controller.source.game.Budget A c l) (hk : 1 ≤ k)
    (codec : Function.LeftInverse C.decode D.encode) (ideal : Ω → P.DK)
    (exactLaw : MeasurePreserving (D.extract ideal) μ
      (Batch.law (P := P) ((uniform n).prod ρ) kg dk enc 1)) :
    let ν := Batch.Payload.tapes P n ρ kg dk enc
    let B := (C.program A c k).context
    D.controller.source.game.ki (law μ (uniform n)) A k ≤
      Hybrid.gap (Batch.hkr ν) (B.nike true) + Hybrid.gap (Batch.cpa ν) B.se +
        Hybrid.gap (Batch.hkr ν) (B.nike false) := by
  have h := D.bound C (bad := ∅) budget hk (MeasurePreserving.id μ) exactLaw
    (ae_of_all _ fun x _ ↦ D.agrees_extract C codec ideal x)
  simpa using h

end Data
end Proofs.BeeKEM.Security.OneSession
