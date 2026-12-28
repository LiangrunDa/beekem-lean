module

public import Proofs.BeeKEM.Security.CostPoolController

@[expose] public section

namespace Proofs.BeeKEM.Security.Cost.Pool

open _root_.Proofs.BeeKEM.Security.Batch
open _root_.Proofs.BeeKEM.Security.Batch.Pool
open IdealSecret MeasureTheory

variable {P : Suite} {W State : Type} {n h N p w m : Nat}
    {D : Delivery P W n h N}

abbrev Viewers (D : Delivery P W n h N) :=
  ∀ peers, Path.Viewer (D.fixed peers)

def Limited (V : Viewers D) (p : Nat) : Prop :=
  ∀ peers, Path.Bounded (V peers) p

abbrev Experiment (P : Suite) (W : Type) (n h N : Nat) :=
  Batch.Tape P (Private P W n h N) N

variable (V : Viewers D)

def hk (j : Bool × Fin h) (b : Bool) (t : Experiment P W n h N) : Tick Bool :=
  let pub := view t
  let other := Path.without (place D.fill pub.peer t.1.2) j.2
  let out := Path.hkrFinish (V pub.peer) j.1 j.2 t.1.1 other pub t.2.2.2 (derived t b)
  ⟨out.value, out.steps + N * 5 + 5⟩

def se (j : Bool × Fin h) (b : Bool) (t : Experiment P W n h N) : Tick Bool :=
  let pub := view t
  let other := Path.without (place D.fill pub.peer t.1.2) j.2
  let out := Path.cpa (V pub.peer) j.1 j.2 t.1.1 other pub
    (fun left right ↦ encrypt (P := P) t.2.2.1 (if b then left else right) t.2.2.2)
  ⟨out.value, out.steps + N * 5 + 5⟩

theorem hk_value (j : Bool × Fin h) (b : Bool) (t : Experiment P W n h N) :
    (hk V j b t).value = D.hkrAt j b t :=
  Path.hkrFinish_value (V (view t).peer) j.1 j.2 (extend D.fill (view t).peer t.1)
    (view t) t.2.2.2 (derived t b)

theorem se_value (j : Bool × Fin h) (b : Bool) (t : Experiment P W n h N) :
    (se V j b t).value = D.cpaAt j b t := by
  let x := extend D.fill (view t).peer t.1
  change (Path.cpa (V (view t).peer) j.1 j.2 x.1 (Path.without x.2 j.2) (view t)
    (fun l r ↦ encrypt (P := P) t.2.2.1 (if b then l else r) t.2.2.2)).value = _
  simp only [Path.cpa, Path.messages_value _ j.1, Path.cpaFinish_value]
  cases b <;> rfl

def simExtras (s : Sim P W h N) : Path.Extras P (width h N) :=
  fun j ↦ (((s.2.1 j).1, s.2.2), (s.2.1 j).2)

theorem seals_value (root : P.PK) (fill : P.SK) (s : Sim P W h N) :
    (Path.seals root fill (simExtras s)).value = finishFrames root fill s := by
  rw [Path.seals, Path.table_value]
  funext i
  simp only [Path.encryptOne, Path.assemble_value]
  rfl

def draws (h N : Nat) := 3 + h * (1 + 2 * N) + (1 + 3 * N)

def output (x : Root.Output P n × Sim P W h N) : Tick Bool :=
  let a := Path.seals x.1.2.1 D.fill (simExtras x.2)
  let z := (V x.2.2.2).run x.2.1 x.1.1 x.1.2.1 a.value x.1.2.2
  ⟨z.value, a.steps + z.steps + 3 * draws h N + 5⟩

theorem output_value (x : Root.Output P n × Sim P W h N) :
    (output V x).value = D.finalView x := by
  simp only [output, Path.Viewer.correct, seals_value]
  rfl

def run (call : Bool × Fin h → Bool → Experiment P W n h N → Tick Bool)
    (b : Bool) (x : (Nat × Nat) × Experiment P W n h N) : Tick Bool :=
  if x.1.1 < 1 ∧ x.1.2 < 2 * h then
    match ((Batch.Path.plan Prod.mk) x.1.1).slot h h x.1.2 with
    | .idle => ⟨false, 12⟩
    | .run j inv =>
      let z := call j b x.2
      ⟨if inv then !z.value else z.value, z.steps + 3 * draws h N + 12⟩
  else ⟨false, 12⟩

theorem run_value (call : Bool × Fin h → Bool → Experiment P W n h N → Tick Bool)
    (b : Bool) (x : (Nat × Nat) × Experiment P W n h N) :
    (run call b x).value = Averaging.run 1 h (fun _ ↦ h) (Batch.Path.plan Prod.mk)
      (fun j bit t ↦ (call j bit t).value) b x := by
  simp only [run, Averaging.run, Averaging.play]
  split
  · split <;> simp_all [Averaging.Slot.play]
  · rfl

def bound (h N p : Nat) :=
  Path.programBound h N p + N * 5 + 5 + 3 * draws h N + 12

theorem run_steps {call : Bool × Fin h → Bool → Experiment P W n h N → Tick Bool}
    (each : ∀ j b t, (call j b t).steps ≤ Path.programBound h N p + N * 5 + 5)
    (b : Bool) (x : (Nat × Nat) × Experiment P W n h N) :
    (run call b x).steps ≤ bound h N p := by
  simp only [run, bound]
  split
  · split
    · exact (show 12 ≤ _ from by omega)
    · exact Nat.add_le_add_right (Nat.add_le_add_right (each _ _ _) _) _
  · exact (show 12 ≤ _ from by omega)

theorem hk_steps (budget : Limited V p)
    (b : Bool) (x : (Nat × Nat) × Experiment P W n h N) :
    (run (hk V) b x).steps ≤ bound h N p :=
  run_steps (fun _ _ _ ↦ Nat.add_le_add_right (Nat.add_le_add_right
    (Path.hkrFinish_steps (budget _) (fun _ ↦ le_refl N) _ _ _ _ _ _ _) _) _) b x

theorem se_steps (budget : Limited V p)
    (b : Bool) (x : (Nat × Nat) × Experiment P W n h N) :
    (run (se V) b x).steps ≤ bound h N p :=
  run_steps (fun _ _ _ ↦ Nat.add_le_add_right (Nat.add_le_add_right
    (Path.cpa_steps (budget _) (fun _ ↦ le_refl N) _ _ _ _ _ _) _) _) b x

theorem output_steps (budget : Limited V p) (x : Root.Output P n × Sim P W h N) :
    (output V x).steps ≤ bound h N p := by
  have lim : ∀ i, width h N i ≤ N := fun _ ↦ le_refl _
  apply le_trans (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add
    (Path.seals_steps _ _ _ lim) (budget _ _ _ _ _ _)) _) _)
  unfold bound Path.programBound Path.common
  omega

theorem bound_poly {h N p : Nat → Nat} (hh : PolyBound h) (hn : PolyBound N)
    (hp : PolyBound p) : PolyBound (fun z ↦ bound (h z) (N z) (p z)) :=
  let drawsBound := ((PolyBound.const 3).add
    (hh.mul ((PolyBound.const 1).add ((PolyBound.const 2).mul hn)))).add
      ((PolyBound.const 1).add ((PolyBound.const 3).mul hn))
  ((((Path.program_poly hh hn hp).add (hn.mul (PolyBound.const 5))).add (PolyBound.const 5)).add
    ((PolyBound.const 3).mul drawsBound)).add (PolyBound.const 12)

theorem controller_limit {C : Controller P W State n h N} {F : Code C}
    (budget : Bounded F p w) (m : Nat) : Limited (viewer F m) (viewBound h N m p w) :=
  viewer_steps F budget m

theorem controller_poly {h N m p w : Nat → Nat} (hh : PolyBound h) (hn : PolyBound N)
    (hm : PolyBound m) (hp : PolyBound p) (hw : PolyBound w) :
    PolyBound (fun z ↦ bound (h z) (N z) (viewBound (h z) (N z) (m z) (p z) (w z))) :=
  bound_poly hh hn (view_poly hh hn hm hp hw)

section Law

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Batch.Path.Sources P W)

theorem output_law (b : Bool) :
    ((Root.outputLaw S.root D.encode b).prod (simulation S h N)).real
      {x | (output V x).value = true} = D.output S b := by
  simp only [output_value, Delivery.output]

variable [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem hk_law (b : Bool) :
    ((Averaging.draw 1 h).prod (tapes S n h N N)).real
      {x | (run (hk V) b x).value = true} = D.testH S b := by
  simp only [run_value, hk_value]
  exact D.testH_law S b

theorem se_law (b : Bool) :
    ((Averaging.draw 1 h).prod (tapes S n h N N)).real
      {x | (run (se V) b x).value = true} = D.testE S b := by
  simp only [run_value, se_value]
  exact D.testE_law S b

end Law

end Proofs.BeeKEM.Security.Cost.Pool
