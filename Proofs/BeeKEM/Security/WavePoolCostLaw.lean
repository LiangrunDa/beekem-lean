module

public import Proofs.BeeKEM.Security.WavePoolCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Wave.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open _root_.Proofs.BeeKEM.Security.Batch.Pool
open Cost (Tick)
open MeasureTheory IdealSecret

variable {P : Suite} {W : Type} {n h N Q : Nat} {D : Cells P W n h N Q}

abbrev Raw (P : Suite) (W : Type) (n h N : Nat) :=
  Nat × Nat × (Nat × Nat) × Cost.Pool.Experiment P W n h N

def address (x : Raw P W n h N) : Address := (x.1, x.2.1, x.2.2.1)

def keyTrial (F : KeyCode P W n h N) (b : Bool) (x : Raw P W n h N) : Tick Bool :=
  let t := x.2.2.2
  F (address x) t.1 (view t) t.2.2.2 (derived t b)

def encTrial (F : EncCode P W n h N) (b : Bool) (x : Raw P W n h N) : Tick Bool :=
  let t := x.2.2.2
  let request := F (address x) t.1 (view t)
  receive request (fun l r ↦ encrypt (P := P) t.2.2.1 (if b then l else r) t.2.2.2)

def publicTest (F : OutCode P W n h N) : PublicProgram P n (Side P W h N) :=
  fun y x ↦ (F y x).value

def EqualLength (len : P.SK → Nat) (F : EncCode P W n h N) : Prop :=
  ∀ a s y r, (F a s y).value = some r → len r.left = len r.right

variable (V : Code D)

theorem legal (len : P.SK → Nat) (fixed : ∀ x y, len x = len y) : EqualLength len (se V) :=
  fun _ _ _ _ _ ↦ fixed _ _

theorem hk_value (b : Bool) (x : Raw P W n h N) :
    (keyTrial (hk V) b x).value = runH D b x := by
  have law := execute_eq (D := D) Pool.Delivery.hkrAt b (address x) x.2.2.2
  refine Eq.trans ?_ law
  simp only [keyTrial, hk, execute]
  cases selectTarget Q h (address x) with
  | none => rfl
  | some t =>
    exact congrArg (answer t)
      (Cost.Pool.hk_value (V t.first t.second t.branch) t.request b x.2.2.2)

theorem se_value (b : Bool) (x : Raw P W n h N) :
    (encTrial (se V) b x).value = runE D b x := by
  have law := execute_eq (D := D) Pool.Delivery.cpaAt b (address x) x.2.2.2
  refine Eq.trans ?_ law
  simp only [encTrial, se, execute]
  cases selectTarget Q h (address x) with
  | none => rfl
  | some t =>
    exact congrArg (answer t)
      (Cost.Pool.se_value (V t.first t.second t.branch) t.request b x.2.2.2)

theorem out_value : publicTest (out V) = publicProgram D := by
  funext y x
  simp only [publicTest, out, publicProgram, runPublic]
  split
  · exact Cost.Pool.output_value _ _
  · rfl

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def keyGame (Q : Nat) (F : KeyCode P W n h N) (b : Bool) : ℝ :=
  (coins S n h N Q).real {x | (keyTrial F b x).value = true}

noncomputable def encGame (Q : Nat) (F : EncCode P W n h N) (b : Bool) : ℝ :=
  (coins S n h N Q).real {x | (encTrial F b x).value = true}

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
theorem out_law {e : P.SK ↪ Bits n} (same : ∀ i, (D i i true).encode = e) :
    outputGame S.root e (publicSide S h N Q) (publicTest (out V)) = testOut D S := by
  rw [out_value, outputGame_eq D S same]

end Proofs.BeeKEM.Security.Wave.Machine
