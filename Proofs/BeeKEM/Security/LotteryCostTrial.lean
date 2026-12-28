module

public import Proofs.BeeKEM.Security.LotteryCostEndpoint

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit

open Cost (Tick ViewBound checkBound check_poly)
open Cost.Selected (post post_iff post_steps)
open Select.Meter (Service)
open Meter.Actor (Code Tagged Fits select runBound run_poly)
open IdealSecret Position MeasureTheory Batch.Path

variable {Ω σ : Type} {P : Suite} {m n p u : Nat}
    (C : Code P m n σ) (V : Service (User m) P n) (q k : Nat)

def missed (t : Transcript (User m)) : Tick Bool :=
  (post k (some t)).both ((allClear q k t).map Bool.not)

theorem missed_iff (t : Transcript (User m)) :
    (missed q k t).value = true ↔ Residual.outside (clear q k) k t := by
  simp only [missed, Tick.both_true, post_iff, Tick.map, allClear_value, Bool.not_eq_true',
    Residual.outside]

def missedBound (m q : Nat) := checkBound (q+1) (q+1) + 2 + (allClearBound m q + 1) + 1

theorem missed_steps (t : Transcript (User m)) (len : t.log.length ≤ q+1)
    (views : ViewBound t.log (q+1)) : (missed q k t).steps ≤ missedBound m q := by
  apply Nat.add_le_add_right _ 1
  apply Nat.add_le_add _ (Nat.add_le_add_right (allClear_steps k q t len views) 1)
  apply post_steps
  rintro _ h
  cases h
  exact ⟨len,views⟩

def trial (b : Bool) (t : Prefix (Bits n) (q+1)) : Tick Bool :=
  let tr := C.run V k (q+1) t (fun _ ↦ b)
  let flag := missed q k tr.value
  ⟨flag.value, tr.steps + flag.steps + 2⟩

def trialBound (m q p u : Nat) := runBound (q+1) p u + missedBound m q + 2

theorem trial_steps {I : Public.Inputs (User m) P} {out : Public.Root (User m) P → Bits n}
    (ok : V.Implements I out) (actor : C.Within (q+1) p) (serv : V.Within (q+1) u)
    (b : Bool) (t : Prefix (Bits n) (q+1)) :
    (trial C V q k b t).steps ≤ trialBound m q p u := by
  obtain ⟨len, views⟩ := C.run_log V k (q+1) ok t (fun _ ↦ b)
  exact Nat.add_le_add_right (Nat.add_le_add (C.run_steps V k _ actor serv t _)
    (missed_steps _ _ _ len views)) 2

theorem trial_poly {m q p u : Nat → Nat} (pm : PolyBound m) (pq : PolyBound q)
    (pp : PolyBound p) (pu : PolyBound u) :
    PolyBound (fun z ↦ trialBound (m z) (q z) (p z) (u z)) :=
  let one := PolyBound.const 1
  let two := PolyBound.const 2
  let s := pq.add one
  let last := (((check_poly s s).add two).add ((allClear_poly pm pq).add one)).add one
  ((run_poly s pp pu).add last).add two

variable (D : Data (User m) Ω P n) (f : Transform Ω n)

theorem trial_iff (x : Ω)
    (ok : V.Implements (D.publicInputs x) (fun a ↦ f x a.op (D.rootOutput x a)))
    (b : Bool) (t : Nat → Bits n) :
    (trial C V q k b (restrict (q+1) t)).value = true ↔
      Residual.outside (clear q k) k (Public.visible
        ((D.derived f).game.run (C.player (q+1)) k (fun _ ↦ b) (x,t))) := by
  rw [← C.visible V k (q+1) D f x ok]
  exact missed_iff _ _ _

variable (A : Ω → Code P m n σ) (B : Ω → Service (User m) P n)
    [MeasurableSpace Ω] [Countable Ω] [MeasurableSingletonClass Ω]

theorem trial_law (μ : Measure Ω) [SFinite μ]
    (ok : ∀ x, (B x).Implements (D.publicInputs x) (fun a ↦ f x a.op (D.rootOutput x a)))
    (b : Bool) :
    (μ.prod (block (uniform n) (q+1))).real
        {x | (trial (A x.1) (B x.1) q k b x.2).value = true} =
      Residual.rate (clear q k) D f (fun x ↦ (A x).player (q+1)) k μ b := by
  let test := {x : Ω × Prefix (Bits n) (q+1) | (trial (A x.1) (B x.1) q k b x.2).value = true}
  have mp := (MeasurePreserving.id μ).prod (restrict_preserving (uniform n) (q+1))
  rw [← mp.measureReal_preimage (Set.to_countable test).measurableSet.nullMeasurableSet]
  unfold Residual.rate
  apply congrArg (Measure.real _)
  ext x
  exact trial_iff (A x.1) (B x.1) q k D f x.1 (ok x.1) b x.2

end Proofs.BeeKEM.Security.Live.Wide.Select.Lottery.Audit
