module

public import Proofs.BeeKEM.Security.ExportUnifiedFamily
public import Proofs.BeeKEM.Security.ExportEfficient

@[expose] public section

namespace Proofs.BeeKEM.Security.Export.Unified.Machine

open _root_.Proofs.BeeKEM.Security.Batch
open IdealSecret MeasureTheory
open Cost (Tick)
open Cost.Path (table table_value table_steps)
open Linear.Machine (FinalCode FinalLimited)

abbrev Code (P : Suite) (W : Type) (n h N : Nat) :=
  Nat → Pool.Private P W n h N → Public P (N+1) → P.DK → Tick Bool

variable {P : Suite} {W : Type} {n h N Q p : Nat} {F : Linear.Roots P W n h N Q}
    (U : FinalCode F) (enc : P.DK → Bits n)

def pack (s : Pool.Private P W n h N) (y : Public P (N+1)) : Tick (Pool.Sim P W h N) :=
  let layers := table (fun j : Fin h ↦ ⟨((s.2 j).1.1, (s.2 j).2), 3⟩)
  let peers := table (fun i : Fin N ↦ ⟨y.peer i.succ, 2⟩)
  ⟨(s.1.2, layers.value, peers.value), layers.steps + peers.steps⟩

theorem pack_value (s : Pool.Private P W n h N) (y : Public P (N+1)) :
    (pack s y).value = side s y := by
  simp only [pack, table_value]
  rfl

def overhead (h N : Nat) := h * 6 + 2 + (N * 5 + 2)

theorem pack_steps (s : Pool.Private P W n h N) (y : Public P (N+1)) :
    (pack s y).steps ≤ overhead h N :=
  Nat.add_le_add (table_steps (p := 3) fun _ ↦ le_rfl) (table_steps (p := 2) fun _ ↦ le_rfl)

def hk : Code P W n h N := fun j s pub key ↦
  if hj : j < Q then
    let a := pack s pub
    let x := Cost.Pool.output (U ⟨j, hj⟩) ((pub.peer 0, pub.focus, enc key), a.value)
    ⟨x.value, x.steps + a.steps + 20⟩
  else ⟨false, 6⟩

def trial (B : Code P W n h N) (b : Bool) (x : Nat × Raw P W n h N) : Tick Bool :=
  B x.1 x.2.1 (view x.2) (Batch.derived x.2 b 0)

def run (F : Linear.Roots P W n h N Q) (enc : P.DK → Bits n) :=
  Wave.select (fun i b (x : Raw P W n h N) ↦ (test (F i) enc).run b x)

theorem hk_value (b : Bool) (x : Nat × Raw P W n h N) :
    (trial (hk U enc) b x).value = run F enc b x := by
  simp only [trial, hk, run, Wave.select, pack_value]
  split
  · exact Cost.Pool.output_value _ _
  · rfl

def limit (h N p : Nat) := Cost.Pool.bound h N p + overhead h N + 20

variable {U}

theorem hk_steps (budget : FinalLimited U p) (j : Nat) (s : Pool.Private P W n h N)
    (pub : Public P (N+1)) (key : P.DK) : (hk U enc j s pub key).steps ≤ limit h N p := by
  rw [hk, limit]
  split
  · rename_i hj
    exact Nat.add_le_add_right (Nat.add_le_add (Cost.Pool.output_steps _ (budget ⟨j, hj⟩) _)
      (pack_steps s pub)) 20
  · change 6 ≤ _
    omega

def KeyTime (B : Code P W n h N) (unit bound : Nat) : Prop :=
  ∀ j s pub key, (B j s pub key).steps * unit ≤ bound

theorem time (budget : FinalLimited U p) (unit : Nat) :
    KeyTime (hk U enc) unit (limit h N p * unit) :=
  fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (hk_steps enc budget _ _ _ _)

theorem limit_poly {h N p : Nat → Nat} (ph : PolyBound h) (pn : PolyBound N)
    (pp : PolyBound p) : PolyBound (fun z ↦ limit (h z) (N z) (p z)) :=
  ((Cost.Pool.bound_poly ph pn pp).add (((ph.mul (PolyBound.const 6)).add
    (PolyBound.const 2)).add ((pn.mul (PolyBound.const 5)).add (PolyBound.const 2)))).add
      (PolyBound.const 20)

variable (U) [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

noncomputable def game (Q : Nat) (B : Code P W n h N) (b : Bool) : ℝ :=
  ((Position.draw Q).prod (Pool.tapes S n h N (N+1))).real {x | (trial B b x).value = true}

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem hk_prob : game S Q (hk U enc) = (observer F enc).prob (hkr (Pool.tapes S n h N)) := by
  funext b
  simp only [game, hk_value, observer_average]
  exact Wave.select_law _ (fun i w (x : Raw P W n h N) ↦ (test (F i) enc).run w x)
    (fun i ↦ hkr (Pool.tapes S n h N) (test (F i) enc))
    (fun _ _ ↦ measurable_of_countable _) (fun _ _ ↦ rfl) b

theorem hk_law (root : S.root = (S.pairs.map Prod.fst).prod S.pairs)
    (law : MeasurePreserving enc S.keys (uniform n)) : game S Q (hk U enc) = testOut F S enc := by
  rw [hk_prob]
  funext b
  rw [observer_average, testOut]
  exact congrArg (fun p ↦ Wave.average p b) (funext fun i ↦
    funext (test_prob (F i) enc S root law))

end Proofs.BeeKEM.Security.Export.Unified.Machine
