module

public import Proofs.BeeKEM.Security.RawAlign
public import Proofs.BeeKEM.Security.WaveAverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Raw

open MeasureTheory Batch.Path IdealSecret
open _root_.Proofs.BeeKEM.Security.Batch

variable {P : Suite} {W : Type} {n h N : Nat}

abbrev Tape (P : Suite) (W : Type) (n h N : Nat) :=
  Batch.Tape P (Private P W n h N) N

def refresh (i : Fin h) (t : Tape P W n h N) : Sample P W n h N :=
  (Pool.refresh i (t.1.1, t.2), t.1.2)

namespace Delivery

variable (D : Delivery P W n h N) (i : Fin h)

def fixed (s : Private P W n h N) : Pool.Delivery P W n h N where
  encode := D.encode
  fill := D.fill
  observe pool w _ _ vs _ := D.observe pool w vs (D.values (i.val+1) s)

def context : Context P (Private P W n h N) where
  count := N
  parent s := ((D.fixed i s).context false i).parent s.1
  message s := ((D.fixed i s).context false i).message s.1
  observe s := ((D.fixed i s).context false i).observe s.1

def nike := (D.context i).nike true

def se := (D.context i).se

theorem legal (len : P.SK → Nat) (fixed : ∀ x, len x = len D.fill) :
    (D.se i).EqualLength len := fun _ _ ↦ fixed _

theorem values_refresh (t : Tape P W n h N) :
    D.values (i.val+1) t.1 = D.values (i.val+1) (hide (refresh i t)) := by
  funext j
  by_cases eq : j = i
  · subst j
    simp [values, hide, refresh]
  · simp only [values, hide, refresh, Pool.refresh, Function.update_of_ne eq]

theorem context_eq (b : Bool) (t : Tape P W n h N) :
    (D.context i).accept b b t =
      D.phase (if b then i.val else i.val+1) (i.val+1) (refresh i t) := by
  refine ((D.fixed i t.1).accept_eq false i b (t.1.1, t.2)).trans ?_
  rw [phase, ← D.values_refresh]
  rfl

end Delivery

variable [MeasurableSpace W] [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins] (S : Path.Sources P W)

theorem refresh_preserving (n N : Nat) (i : Fin h) :
    MeasurePreserving (refresh i) (tapes S n h N N) (samples S n h N) := by
  let keys := Measure.pi fun _ : Fin h ↦ uniform n
  exact ((Pool.refresh_preserving S n N i).prod (MeasurePreserving.id keys)).comp
    (Path.Sources.exchange (Pool.own S n h N) keys (S.block N))

namespace Delivery

variable (D : Delivery P W n h N)
    [Countable W] [MeasurableSingletonClass W] [Countable P.PK] [Countable P.SK]
    [Countable P.DK] [Countable P.Coins] [MeasurableSingletonClass P.PK]
    [MeasurableSingletonClass P.SK] [MeasurableSingletonClass P.DK]
    [MeasurableSingletonClass P.Coins]

theorem stage (i : Fin h) (b : Bool) :
    outcome (tapes S n h N) (D.context i) b b =
      D.rate S (if b then i.val else i.val+1) (i.val+1) := by
  let E := {w | D.phase (if b then i.val else i.val+1) (i.val+1) w = true}
  have pre : {t | (D.context i).accept b b t = true} = refresh i ⁻¹' E := by
    ext t
    exact iff_of_eq (congrArg (· = true) (D.context_eq i b t))
  rw [outcome, pre, rate]
  exact (refresh_preserving S n N i).measureReal_preimage
    (Set.to_countable E).measurableSet.nullMeasurableSet

theorem signed_path (i : Fin h) :
    D.rate S i.val (i.val+1) - D.prob S (i.val+1) =
      diff (hkr (tapes S n h N) (D.nike i)) + diff (cpa (tapes S n h N) (D.se i)) := by
  have left := D.stage S i true
  have right := D.stage S i false
  simp only [Bool.false_eq_true, ↓reduceIte, rate_self] at left right
  rw [← left, ← right, diff, diff, nike, se, hkr_eq, hkr_eq, cpa_eq, cpa_eq, sub_add_sub_cancel]

end Delivery
end Proofs.BeeKEM.Security.Raw
