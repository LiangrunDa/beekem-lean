module

public import Proofs.BeeKEM.Security.CostOneReplay
public import Proofs.BeeKEM.Security.OneFamily

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.One

open OneSession IdealSecret

variable {P : Suite} {n q : Nat} (C : Codec P n) (A : Player P n)

abbrev Seed (P : Suite) (n : Nat) := Batch.Payload.Seed n (PublicKeys P)

def version (p : Batch.Public P 1) (parent : P.PK) (ct : P.CT) : Version P :=
  ⟨parent, p.focus, [(p.peer 0, ct)]⟩

theorem pack (p : Batch.Public P 1) (parent : P.PK) (ct : Fin 1 → P.CT) :
    version p parent (ct 0) = p.pack parent ct := by
  simp [version, Batch.Public.pack, List.ofFn_succ]

def hkr (c k : Nat) (m : Bool) (w : Seed P n) (p : Batch.Public P 1)
    (coins : P.Coins) (key : P.DK) : Tick Bool :=
  let msg := C.decode (if m then w.1.1 else w.1.2)
  let ct := P.enc key msg coins
  let out := observe A c k w.2.1 (version p w.2.2 ct) w.1.1
  ⟨out.value, out.steps + 9⟩

def messages (w : Seed P n) : Tick (P.SK × P.SK) :=
  ⟨(C.decode w.1.1, C.decode w.1.2), 5⟩

theorem equal_length (w : Seed P n) :
    C.length (messages C w).value.1 = C.length (messages C w).value.2 :=
  (C.fixed _).trans (C.fixed _).symm

def receive (c k : Nat) (w : Seed P n) (p : Batch.Public P 1) (ct : P.CT) : Tick Bool :=
  let out := observe A c k w.2.1 (version p w.2.2 ct) w.1.1
  ⟨out.value, out.steps + 5⟩

def cpa (c k : Nat) (w : Seed P n) (p : Batch.Public P 1)
    (exchange : P.SK → P.SK → P.CT) : Tick Bool :=
  let pair := messages C w
  let ct := exchange pair.value.1 pair.value.2
  let out := receive A c k w p ct
  ⟨out.value, pair.steps + 1 + out.steps⟩

def nike (c k : Nat) (m : Bool) : Batch.HKR P (Seed P n) where
  count := 1
  finish w p coins keys := (hkr C A c k m w p (coins 0) (keys 0)).value

def se (c k : Nat) : Batch.CPA P (Seed P n) where
  count := 1
  choose w _ b := if b then (messages C w).value.1 else (messages C w).value.2
  finish w p ct := (receive A c k w p (ct 0)).value

theorem nike_eq (c k : Nat) (m : Bool) :
    nike C A c k m = (C.program A c k).context.nike m := by
  unfold nike Batch.Context.nike
  congr 1
  funext w p coins keys
  simp only [hkr, observe_value]
  erw [pack p w.2.2 (Batch.encrypt (P := P) keys
    (C.decode (if m then w.1.1 else w.1.2)) coins)]
  rfl

theorem se_eq (c k : Nat) :
    se C A c k = (C.program A c k).context.se := by
  unfold se Batch.Context.se
  congr 1
  · funext w p b
    cases b <;> rfl
  · funext w p ct
    simp only [receive, observe_value]
    erw [pack]
    rfl

theorem hkr_run (c k : Nat) (m b : Bool) (t : Batch.Tape P (Seed P n) 1) :
    (hkr C A c k m t.1 (Batch.view t) (t.2.2.2 0) (Batch.derived t b 0)).value =
      ((C.program A c k).context.nike m).run b t := by
  simp only [hkr, observe_value]
  erw [pack (Batch.view t) t.1.2.2 (Batch.encrypt (P := P) (Batch.derived t b)
    (C.decode (if m then t.1.1.1 else t.1.1.2)) t.2.2.2)]
  rfl

theorem cpa_run (c k : Nat) (b : Bool) (t : Batch.Tape P (Seed P n) 1) :
    (cpa C A c k t.1 (Batch.view t) (fun left right ↦
      P.enc (t.2.2.1 0) (if b then left else right) (t.2.2.2 0))).value =
      (C.program A c k).context.se.run b t := by
  simp only [cpa, messages, receive, observe_value]
  erw [pack (Batch.view t) t.1.2.2 (Batch.encrypt (P := P) t.2.2.1
    (if b then C.decode t.1.1.1 else C.decode t.1.1.2) t.2.2.2)]
  cases b <;> rfl

variable {A}

def programBound (q : Nat) := observeBound q + 11

theorem hkr_steps (hA : Game.QueryBound A q) (c k : Nat) (m : Bool)
    (w : Seed P n) (p : Batch.Public P 1) (coins : P.Coins) (key : P.DK) :
    (hkr C A c k m w p coins key).steps ≤ programBound q :=
  Nat.add_le_add (observe_steps hA _ _ _ _ _) (show 9 ≤ 11 from by decide)

theorem cpa_steps (hA : Game.QueryBound A q) (c k : Nat) (w : Seed P n)
    (p : Batch.Public P 1) (exchange : P.SK → P.SK → P.CT) :
    (cpa C A c k w p exchange).steps ≤ programBound q := by
  simp only [cpa, receive, messages, programBound]
  have h := observe_steps hA c k w.2.1
    (version p w.2.2 (exchange (C.decode w.1.1) (C.decode w.1.2))) w.1.1
  omega

theorem program_poly {q : Nat → Nat} (hq : PolyBound q) :
    PolyBound (fun z ↦ programBound (q z)) :=
  (observe_poly hq).add (PolyBound.const 11)

section Families

open MeasureTheory
open scoped ENNReal

variable {Ω : Nat → Type} {P : Nat → Suite} {bits q u : Nat → Nat}
    [∀ z, MeasurableSpace (Ω z)] (T : Series Ω P bits) {A : Players P bits}

theorem uniform_time (queries : ∀ z, Game.QueryBound (A z) (q z))
    (hq : PolyBound q) (hu : PolyBound u) :
    ∃ bound, PolyBound bound ∧ ∀ z k (w : Seed (P z) (bits z)) (p : Batch.Public (P z) 1),
      (∀ m coins key,
        (hkr (T.codec z) (A z) (q z) k m w p coins key).steps * u z ≤ bound z) ∧
      (∀ exchange, (cpa (T.codec z) (A z) (q z) k w p exchange).steps * u z ≤ bound z) :=
  ⟨_, (program_poly hq).mul hu, fun z k w p ↦
    ⟨fun m coins key ↦ Nat.mul_le_mul_right _ (hkr_steps (T.codec z) (queries z) (q z) k m w p coins key),
      fun exchange ↦ Nat.mul_le_mul_right _ (cpa_steps (T.codec z) (queries z) (q z) k w p exchange)⟩⟩

variable [∀ z, Countable (Ω z)] [∀ z, MeasurableSingletonClass (Ω z)]
  [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
  [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
  [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
  [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
  [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
  [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]
  {T} {p : Series.Sources P}

theorem pairing_bound (pair : T.Pairing p) (queries : ∀ z, Game.QueryBound (A z) (q z))
    (z k : Nat) (hk : 1 ≤ k) :
    let ν := Series.tapes (bits := bits) p z
    let H := fun m ↦ ENNReal.ofReal (Hybrid.gap (Batch.hkr ν)
      (nike (T.codec z) (A z) (q z) k m))
    let E := ENNReal.ofReal (Hybrid.gap (Batch.cpa ν) (se (T.codec z) (A z) (q z) k))
    T.protocol.experiment.gap A z k ≤ H true + E + H false + (pair.error z + pair.error z) := by
  simp only [nike_eq, se_eq]
  exact pair.bound queries z k hk

end Families

end Proofs.BeeKEM.Security.Cost.One
