module

public import Proofs.BeeKEM.Security.SelectCostActorRecord

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor

open Cost (Tick)
open Cost.Exposed (AnswerTo)
open IdealSecret Position MeasureTheory

variable {Ω σ : Type} {P : Suite} {m n p u : Nat}
    (C : Actor (User m) (AnswerTo (User m) P n) σ) (V : Service (User m) P n) (q k : Nat)

def trial (b : Bool) (t : Prefix (Bits n) (q+1)) : Tick Bool :=
  let tr := C.run V k (q+1) t (fun _ ↦ b)
  let flag := Log.uncovered q k tr.value
  ⟨flag.value, tr.steps + flag.steps + 2⟩

def trialBound (m q p u : Nat) :=
  runBound (q+1) p u + Log.uncoveredBound m q + 2

theorem trial_steps {I : Public.Inputs (User m) P} {out : Public.Root (User m) P → Bits n}
    (ok : V.Implements I out) (actor : C.Within (q+1) p) (serv : V.Within (q+1) u)
    (b : Bool) (t : Prefix (Bits n) (q+1)) :
    (C.trial V q k b t).steps ≤ trialBound m q p u := by
  obtain ⟨len, views⟩ := C.run_log V k (q+1) ok t (fun _ ↦ b)
  apply Nat.add_le_add_right _ 2
  exact Nat.add_le_add (C.run_steps V k _ actor serv t _) (Log.uncovered_steps _ _ _ len views)

theorem trial_poly {m q p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ trialBound (m z) (q z) (p z) (u z)) :=
  ((run_poly (pq.add (PolyBound.const 1)) pp pu).add (Log.uncovered_poly pm pq)).add
    (PolyBound.const 2)

variable (D : Data (User m) Ω P n) (f : Transform Ω n)

theorem trial_iff (x : Ω)
    (ok : V.Implements (D.publicInputs x) (fun a ↦ f x a.op (D.rootOutput x a)))
    (b : Bool) (t : Nat → Bits n) :
    (C.trial V q k b (restrict (q+1) t)).value = true ↔
      PastLog.Uncovered q k (Public.visible
        ((D.derived f).game.run (C.player (q+1)) k (fun _ ↦ b) (x,t))) := by
  rw [← C.visible V k (q+1) D f x ok]
  exact Log.uncovered_iff _ _ _

variable (A : Ω → Actor (User m) (AnswerTo (User m) P n) σ)
    (B : Ω → Service (User m) P n) [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

theorem trial_law (μ : Measure Ω) [SFinite μ]
    (ok : ∀ x, (B x).Implements (D.publicInputs x) (fun a ↦ f x a.op (D.rootOutput x a)))
    (b : Bool) :
    (μ.prod (block (uniform n) (q+1))).real
        {x | ((A x.1).trial (B x.1) q k b x.2).value = true} =
      PastLog.rate q k D f (fun x ↦ (A x).player (q+1)) μ b := by
  let test := {x : Ω × Prefix (Bits n) (q+1) | ((A x.1).trial (B x.1) q k b x.2).value = true}
  have mp := (MeasurePreserving.id μ).prod (restrict_preserving (uniform n) (q+1))
  rw [← mp.measureReal_preimage (Set.to_countable test).measurableSet.nullMeasurableSet]
  unfold PastLog.rate
  apply congrArg (Measure.real _)
  ext x
  exact (A x.1).trial_iff (B x.1) q k D f x.1 (ok x.1) b x.2

end Proofs.BeeKEM.Security.Live.Wide.Select.Meter.Actor
