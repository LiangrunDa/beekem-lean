module

public import Proofs.BeeKEM.Security.LinearPoolCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Linear.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open _root_.Proofs.BeeKEM.Security.Batch.Pool
open Wave.Machine (receive setup limit limit_eq OutTime)
open MeasureTheory IdealSecret

variable {P : Suite} {W : Type} {n h N Q p : Nat} {D : Cells P W n h N Q}
    {F : Roots P W n h N Q} {V : Code D} {U : FinalCode F}

theorem hk_steps (budget : Limited V p) (a : Address) (s : Private P W n h N) (y : Public P N)
    (coins : Fin N → P.Coins) (keys : Fin N → P.DK) :
    (hk V a s y coins keys).steps ≤ limit h N p := by
  rw [limit_eq, hk]
  cases selectTarget Q h a with
  | none =>
    change 20 ≤ _
    unfold setup
    omega
  | some t =>
    exact Nat.add_le_add_right (Cost.Path.hkrFinish_steps
      (budget t.index t.branch y.peer) (fun _ ↦ le_refl N)
      t.request.1 t.request.2 s.1 _ y coins keys) _

theorem se_steps (budget : Limited V p) (a : Address) (s : Private P W n h N) (y : Public P N)
    (send : P.SK → P.SK → Fin N → P.CT) :
    (receive (se V a s y) send).steps ≤ limit h N p := by
  rw [limit_eq, se]
  cases selectTarget Q h a with
  | none =>
    change 20 ≤ _
    unfold setup
    omega
  | some t =>
    let C := D t.index t.branch
    let blocks := Cost.Path.without (place C.fill y.peer s.2) t.request.2
    have bound := Cost.Path.cpa_steps (budget t.index t.branch y.peer)
      (fun _ ↦ le_refl N) t.request.1 t.request.2 s.1 blocks y send
    simp only [Cost.Path.cpa, blocks, C] at bound
    simp only [receive]
    omega

theorem out_steps (budget : FinalLimited U p) (y : Root.Output P n) (x : Wave.Side P W h N) :
    (out U y x).steps ≤ limit h N p :=
  Wave.Machine.out_steps (D := diagonal F) (V := fun i _ _ ↦ U i)
    (fun i _ _ ↦ budget i) y x

def KeyTime (B : KeyCode P W n h N) (unit bound : Nat) : Prop :=
  ∀ a s y coins keys, (B a s y coins keys).steps * unit ≤ bound

def EncTime (B : EncCode P W n h N) (unit bound : Nat) : Prop :=
  ∀ a s y send, (receive (B a s y) send).steps * unit ≤ bound

theorem time (budget : Limited V p) (unit : Nat) :
    KeyTime (hk V) unit (limit h N p * unit) ∧
    EncTime (se V) unit (limit h N p * unit) :=
  ⟨fun _ _ _ _ _ ↦ Nat.mul_le_mul_right _ (hk_steps budget _ _ _ _ _),
   fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (se_steps budget _ _ _ _)⟩

theorem final_time (budget : FinalLimited U p) (unit : Nat) :
    OutTime (out U) unit (limit h N p * unit) :=
  fun _ _ ↦ Nat.mul_le_mul_right _ (out_steps budget _ _)

variable (V U) [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def keyGame (Q : Nat) (B : KeyCode P W n h N) (b : Bool) : ℝ :=
  (coins S n h N Q).real {x | (keyTrial B b x).value = true}

noncomputable def encGame (Q : Nat) (B : EncCode P W n h N) (b : Bool) : ℝ :=
  (coins S n h N Q).real {x | (encTrial B b x).value = true}

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem hk_law : keyGame S Q (hk V) = testH D S := by
  funext b
  simp only [keyGame, hk_value, testH_law]

theorem se_law : encGame S Q (se V) = testE D S := by
  funext b
  simp only [encGame, se_value, testE_law]

omit [Countable P.SK] [MeasurableSingletonClass P.SK] in
theorem out_law {e : P.SK ↪ Bits n} (same : ∀ i, (F i).encode = e) :
    Wave.outputGame S.root e (Wave.publicSide S h N Q) (Wave.Machine.publicTest (out U)) =
      testOut F S := by
  rw [out_value, outputGame_eq F S same]

end Proofs.BeeKEM.Security.Linear.Machine
