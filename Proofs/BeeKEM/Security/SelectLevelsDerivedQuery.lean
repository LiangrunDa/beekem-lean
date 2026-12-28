module

public import Proofs.BeeKEM.Security.SelectLevelsDerivedCode
public import Proofs.BeeKEM.Security.OracleOneKeyCostRun
public import Proofs.BeeKEM.Security.OracleSingleCostRun

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Select.Meter (Classifier)
open Select.Meter.Actor (Code Tagged fixed fixed_fits select)
open Select.Common.Compile (Checker)
open AllowedTargets (combine)
open Flex.Machine (target answer)
open Wave.Machine (receive)

variable {L p u : Nat} {σ : Type}

namespace DerivedCode

open Oracle
open Oracle.Single.Meter (serve)

variable {R : Nat}
    {D : Fin L → Fin R → Bool → Flex.Delivery P (Plain.Reserve P n m q h) n h (count m q h)}
    (places : Fin (L*R) → Place m q) (V : Flex.Machine.Code (combine D))
    (a : Flex.Machine.Address) (i : Nat)

local notation "N" => count m q h
local notation "W" => Groups.FlexTape P n m q h

def request (t : Batch.Tape P W (N+1)) (y : OneKey.Meter.Input P) : Tick Bool :=
  OneKey.Meter.assemble i t y (Trials.eval L R h a (fun _ _ _ ↦ false))
    (fun pub replies ↦ keys places V a t.1 pub t.2.2.2 replies)

theorem request_value (b : Bool) (x : OneKey.Sample P W (N+1)) :
    (request places V a i x.1 (OneKey.Meter.challenge (P := P) b x.2)).value =
      Trials.eval L R h a fun j w l ↦
        (OneKey.compile ((source (places j)).hk l ((combine D j w).nike l)) (N+1)).play i b x := by
  rw [request,OneKey.Meter.assemble_value]
  simp only [keys, Trials.eval]
  cases Flex.Machine.target (L*R) h a with
  | none => split <;> rfl
  | some t =>
    dsimp only
    erw [OneKey.Meter.trial_eq i
      ((source (places t.index)).hk t.layer ((combine D t.index t.branch).nike t.layer)) b x]
    change _ = answer t.branch (if i < (N+1) then _ else false)
    split
    · simp only [localize_value,Flex.Machine.hkr_value]
      rfl
    · rfl

def encrypt (t : CipherSample P W N) : Tick (Single.Meter.Once P) :=
  Single.Meter.prepare i t (Trials.eval L R h a (fun _ _ _ ↦ false))
    (cipher places V a t.1.1 (Single.publicView t))

theorem encrypt_legal (t : CipherSample P W N) (len : P.SK → Nat)
    (fixed : ∀ x y, len x = len y) :
    ∀ l r z, (encrypt places V a i t).value = .ask l r z → len l = len r :=
  Single.Meter.prepare_legal i t _ _ (legal places V len fixed a _ _)

theorem encrypt_value (b : Bool) (x : Single.Sample P W N) :
    (serve (encrypt places V a i x.1) (Single.Meter.challenge (P := P) b x.2.1 x.2.2)).value =
      Trials.eval L R h a fun j w l ↦
        (Single.compile ((source (places j)).se l ((combine D j w).se l)) N).play i b x := by
  rw [encrypt,Single.Meter.serve_value]
  simp only [cipher, Trials.eval]
  cases Flex.Machine.target (L*R) h a with
  | none => split <;> rfl
  | some t =>
    dsimp only
    erw [Single.Meter.trial_eq i
      ((source (places t.index)).se t.layer ((combine D t.index t.branch).se t.layer)) b x]
    change _ = answer t.branch (if i < N then _ else false)
    split
    · simp only [receive,localize_value,Flex.Machine.messages_value,Flex.Machine.cpa_value]
      rfl
    · rfl

variable {V} (ok : Flex.Machine.Limited V p)
include ok

theorem request_steps (t : Batch.Tape P W (N+1)) (y : OneKey.Meter.Input P) :
    (request places V a i t y).steps ≤ bound h N p + OneKey.Meter.overhead (N+1) :=
  OneKey.Meter.assemble_steps i t y _ _ fun _ _ ↦ keys_steps places ok a t.1 _ t.2.2.2 _

theorem encrypt_steps (t : CipherSample P W N) (send : P.SK → P.SK → P.CT) :
    (serve (encrypt places V a i t) send).steps ≤ bound h N p + Single.Meter.overhead N :=
  (Single.Meter.serve_steps i t _ _ send).trans
    (Nat.add_le_add_right (cipher_steps places ok a _ _ _) _)

end DerivedCode

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
