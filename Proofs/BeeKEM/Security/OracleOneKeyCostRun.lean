module

public import Proofs.BeeKEM.Security.OracleOneKeyCost

@[expose] public section

namespace Proofs.BeeKEM.Security

open Cost (Tick)
open MeasureTheory Averaging
open Oracle.OneKey.Meter (Input assemble assemble_value assemble_steps overhead challenge trial_eq)
open Flex.Machine (Address target answer)

namespace Raw.Machine

variable {P : Suite} {W : Type} {n h N Q p : Nat} {D : Cells P W n h N Q}
    (V : Code D) (a : Address) (i : Nat) (t : Batch.Tape P (Private P W n h N) N)
    (y : Input P)

def queryOne : Tick Bool :=
  assemble i t y (execute D a (fun _ _ ↦ false))
    (fun pub keys ↦ hk V a t.1 pub t.2.2.2 keys)

theorem queryOne_value (b : Bool) (x : Oracle.OneKey.Sample P (Private P W n h N) N) :
    (queryOne V a i x.1 (challenge (P := P) b x.2)).value =
      execute D a fun C j ↦ (Oracle.OneKey.compile (C.nike j) N).play i b x := by
  rw [queryOne, assemble_value]
  simp only [hk, execute]
  cases eq : target Q h a with
  | none => split <;> rfl
  | some t =>
    dsimp only
    erw [trial_eq i ((D t.index t.branch).nike t.layer) b x]
    change _ = answer t.branch (if i < N then _ else false)
    split
    · exact congrArg (answer t.branch) (hkr_value _ _ _ _ _ _)
    · rfl

theorem queryOne_steps (budget : Limited V p) :
    (queryOne V a i t y).steps ≤ limit h N p + overhead N :=
  assemble_steps i t y _ _ fun _ _ ↦ hk_steps budget a t.1 _ t.2.2.2 _

def OneTime (unit bound : Nat) :=
  ∀ a i t y, (queryOne V a i t y).steps * unit ≤ bound

theorem one_time (budget : Limited V p) (unit : Nat) :
    OneTime V unit ((limit h N p + overhead N) * unit) :=
  fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (queryOne_steps V _ _ _ _ budget)

def oneExperiment (b : Bool) (x : Address × Nat × Oracle.OneKey.Sample P (Private P W n h N) N) :
    Bool :=
  (queryOne V x.1 x.2.1 x.2.2.1 (challenge (P := P) b x.2.2.2)).value

theorem oneExperiment_value (b : Bool)
    (x : Address × Nat × Oracle.OneKey.Sample P (Private P W n h N) N) :
    oneExperiment V b x =
      execute D x.1 (fun C i ↦ (Oracle.OneKey.compile (C.nike i) N).play x.2.1 b x.2.2) :=
  queryOne_value V x.1 x.2.1 b x.2.2

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (S : Batch.Path.Sources P W)

theorem oneExperiment_law (b : Bool) :
    ((draw Q h).prod ((Position.draw N).prod
      (Oracle.OneKey.samples (own S n h N) S.pairs S.keys S.coins N))).real
      {x | oneExperiment V b x = true} =
      ((nike D).translate (fun C ↦ Oracle.OneKey.compile C N)).prob
        (Oracle.OneKey.prob (own S n h N) S.pairs S.keys S.coins) b := by
  rw [Sampler.prob_translate]
  simp only [oneExperiment_value]
  exact trial_law (D := D) ((Position.draw N).prod
      (Oracle.OneKey.samples (own S n h N) S.pairs S.keys S.coins N))
    (fun C i w t ↦ (Oracle.OneKey.compile (C.nike i) N).play t.1 w t.2)
    Delivery.nike (fun C ↦ Oracle.OneKey.prob (own S n h N) S.pairs S.keys S.coins
      (Oracle.OneKey.compile C N)) (fun _ _ _ ↦ rfl) b

end Raw.Machine

namespace Flex.Machine

variable {P : Suite} {W : Type} {n h N Q p : Nat} {D : Cells P W n h N Q}
    (V : Code D) (a : Address) (i : Nat) (t : Batch.Tape P (Private P W n h N) (N+1))
    (y : Input P)

def queryOne : Tick Bool :=
  assemble i t y (execute D a (fun _ _ ↦ false))
    (fun pub keys ↦ hk V a t.1 pub t.2.2.2 keys)

theorem queryOne_value (b : Bool) (x : Oracle.OneKey.Sample P (Private P W n h N) (N+1)) :
    (queryOne V a i x.1 (challenge (P := P) b x.2)).value =
      execute D a fun C j ↦ (Oracle.OneKey.compile (C.nike j) (N+1)).play i b x := by
  rw [queryOne, assemble_value]
  simp only [hk, execute]
  cases eq : target Q h a with
  | none => split <;> rfl
  | some t =>
    dsimp only
    erw [trial_eq i ((D t.index t.branch).nike t.layer) b x]
    change _ = answer t.branch (if i < (N+1) then _ else false)
    split
    · exact congrArg (answer t.branch) (hkr_value _ _ _ _ _ _)
    · rfl

theorem queryOne_steps (budget : Limited V p) :
    (queryOne V a i t y).steps ≤ limit h N p + overhead (N+1) :=
  assemble_steps i t y _ _ fun _ _ ↦ hk_steps budget a t.1 _ t.2.2.2 _

def OneTime (unit bound : Nat) :=
  ∀ a i t y, (queryOne V a i t y).steps * unit ≤ bound

theorem one_time (budget : Limited V p) (unit : Nat) :
    OneTime V unit ((limit h N p + overhead (N+1)) * unit) :=
  fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (queryOne_steps V _ _ _ _ budget)

def oneExperiment (b : Bool) (x : Address × Nat × Oracle.OneKey.Sample P (Private P W n h N) (N+1)) :
    Bool :=
  (queryOne V x.1 x.2.1 x.2.2.1 (challenge (P := P) b x.2.2.2)).value

theorem oneExperiment_value (b : Bool)
    (x : Address × Nat × Oracle.OneKey.Sample P (Private P W n h N) (N+1)) :
    oneExperiment V b x =
      execute D x.1 (fun C i ↦ (Oracle.OneKey.compile (C.nike i) (N+1)).play x.2.1 b x.2.2) :=
  queryOne_value V x.1 x.2.1 b x.2.2

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] [Countable W] [MeasurableSingletonClass W]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]
    (S : Batch.Path.Sources P W)

theorem oneExperiment_law (b : Bool) :
    ((draw Q h).prod ((Position.draw (N+1)).prod
      (Oracle.OneKey.samples (own S n h N) S.pairs S.keys S.coins (N+1)))).real
      {x | oneExperiment V b x = true} =
      ((nike D).translate (fun C ↦ Oracle.OneKey.compile C (N+1))).prob
        (Oracle.OneKey.prob (own S n h N) S.pairs S.keys S.coins) b := by
  rw [Sampler.prob_translate]
  simp only [oneExperiment_value]
  exact trial_law (D := D) ((Position.draw (N+1)).prod
      (Oracle.OneKey.samples (own S n h N) S.pairs S.keys S.coins (N+1)))
    (fun C i w t ↦ (Oracle.OneKey.compile (C.nike i) (N+1)).play t.1 w t.2)
    Delivery.nike (fun C ↦ Oracle.OneKey.prob (own S n h N) S.pairs S.keys S.coins
      (Oracle.OneKey.compile C (N+1))) (fun _ _ _ ↦ rfl) b

end Flex.Machine

end Proofs.BeeKEM.Security
