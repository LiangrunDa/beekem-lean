module

public import Proofs.BeeKEM.Security.SelectLevelsPrepare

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

namespace OriginalCode

open Raw.Machine

variable {R : Nat}
    {D : Fin L → Fin R → Bool → Raw.Delivery P (Plain.Reserve P n m q h) n h (count m q h)}
    (places : Fin (L*R) → Place m q) (V : Raw.Machine.Code (combine D))

def keys : KeyCode P (Plain.Reserve P n m q h) n h (count m q h) := fun a s y coins shares ↦
  match Flex.Machine.target (L*R) h a with
  | none => ⟨false,12⟩
  | some t =>
    let j := places t.index
    let tape := localize j s
    let z := hkrFinish (V t.index t.branch) t.layer tape.value y coins shares
    ⟨answer t.branch (if t.layer.val < j.1.keep j.2 then z.value else false),
      z.steps + setup h (count m q h) + tape.steps + 12⟩

def cipher : EncCode P (Plain.Reserve P n m q h) n h (count m q h) := fun a s y ↦
  match Flex.Machine.target (L*R) h a with
  | none => ⟨none,12⟩
  | some t =>
    let j := places t.index
    let tape := localize j s
    let pair := messages (combine D t.index t.branch) t.layer tape.value y
    let finish ct :=
      let z := cpaFinish (V t.index t.branch) t.layer tape.value y ct
      (⟨answer t.branch (if t.layer.val < j.1.keep j.2 then z.value else false),
        z.steps⟩ : Tick Bool)
    ⟨some ⟨pair.value.1,pair.value.2,finish⟩,
      pair.steps + setup h (count m q h) + tape.steps + 12⟩

def output : OutCode P (Plain.Reserve P n m q h) n h (count m q h) := fun y x ↦
  match Flex.Machine.target (L*R) h x.1 with
  | none => ⟨false,12⟩
  | some t =>
    let j := places t.index
    let tape := localRoot j x.2
    let z := publicFinish (V t.index t.branch) t.layer y tape.value
    ⟨answer t.branch (if t.layer.val < j.1.keep j.2 then z.value else false),
      z.steps + setup h (count m q h) + tape.steps + 12⟩

theorem output_value (y : Batch.Root.Output P n)
    (x : Flex.Machine.Address × Groups.RootTape P n m q h) :
    (output places V y x).value =
      Trials.eval L R h x.1 (fun j b l ↦
        (source (places j)).output (combine D j b) l y x.2) := by
  simp only [output, Trials.eval]
  cases Flex.Machine.target (L*R) h x.1 with
  | none => rfl
  | some t =>
    simp only [localRoot_value,public_value]
    rfl

theorem keys_value (w : Bool)
    (x : Flex.Machine.Address × Raw.Tape P (Plain.Reserve P n m q h) n h (count m q h)) :
    (keyTrial (keys places V) w x).value =
      Trials.eval L R h x.1 (fun j b l ↦
        ((source (places j)).hk l ((combine D j b).nike l)).run w x.2) := by
  simp only [keyTrial, keys, Trials.eval]
  cases Flex.Machine.target (L*R) h x.1 with
  | none => rfl
  | some t =>
    simp only [localize_value,hkr_value]
    rfl

theorem cipher_value (w : Bool)
    (x : Flex.Machine.Address × Raw.Tape P (Plain.Reserve P n m q h) n h (count m q h)) :
    (encTrial (cipher places V) w x).value =
      Trials.eval L R h x.1 (fun j b l ↦
        ((source (places j)).se l ((combine D j b).se l)).run w x.2) := by
  simp only [encTrial, cipher, Trials.eval]
  cases Flex.Machine.target (L*R) h x.1 with
  | none => rfl
  | some t =>
    simp only [receive,localize_value,messages_value,cpa_value]
    cases w <;> rfl

def bound (h N p : Nat) := Raw.Machine.limit h N p + prepBound h + 12

theorem poly {h N p : Nat → Nat} (ph : PolyBound h) (pn : PolyBound N) (pp : PolyBound p) :
    PolyBound (fun z ↦ bound (h z) (N z) (p z)) :=
  ((limit_poly ph pn pp).add (prep_poly ph)).add (PolyBound.const 12)

theorem legal (len : P.SK → Nat) (fixed : ∀ x y, len x = len y) :
    ∀ a s y r, (cipher places V a s y).value = some r → len r.left = len r.right :=
  fun _ _ _ _ _ ↦ fixed _ _

variable {V} (ok : Limited V p)
include ok

theorem keys_steps (a : Flex.Machine.Address) (s : Groups.RawTape P n m q h)
    (y : Batch.Public P (count m q h)) (coins : Fin (count m q h) → P.Coins)
    (shares : Fin (count m q h) → P.DK) :
    (keys places V a s y coins shares).steps ≤ bound h (count m q h) p := by
  rw [keys,bound]
  cases Flex.Machine.target (L*R) h a with
  | none => exact Nat.le_add_left _ _
  | some t =>
    apply Nat.add_le_add_right _ 12
    exact Nat.add_le_add ((Nat.add_le_add_right
      (hkr_steps t.layer _ y (ok t.index t.branch) coins shares) _).trans
      (Nat.le_add_right _ 9)) (localize_steps _ _)

theorem cipher_steps (a : Flex.Machine.Address) (s : Groups.RawTape P n m q h)
    (y : Batch.Public P (count m q h)) (send : P.SK → P.SK → Index m q h → P.CT) :
    (receive (cipher places V a s y) send).steps ≤ bound h (count m q h) p := by
  rw [cipher,bound,Raw.Machine.limit]
  cases Flex.Machine.target (L*R) h a with
  | none => exact Nat.le_add_left _ _
  | some t =>
    let tape := localize (places t.index) s
    let pair := messages (combine D t.index t.branch) t.layer tape.value y
    have msteps : pair.steps = 8 := rfl
    have low : tape.steps ≤ prepBound h := localize_steps _ _
    have high := cpa_steps t.layer tape.value y (ok t.index t.branch)
      (send pair.value.1 pair.value.2)
    simp only [receive]
    dsimp only [pair,tape] at msteps low high
    omega

theorem output_steps (y : Batch.Root.Output P n)
    (x : Flex.Machine.Address × Groups.RootTape P n m q h) :
    (output places V y x).steps ≤ bound h (count m q h) p := by
  rw [output,bound]
  cases Flex.Machine.target (L*R) h x.1 with
  | none => exact Nat.le_add_left _ _
  | some t =>
    apply Nat.add_le_add_right _ 12
    exact Nat.add_le_add ((Nat.add_le_add_right
      (public_steps t.layer (ok t.index t.branch) y _) _).trans
      (Nat.le_add_right _ 9)) (localRoot_steps _ _)

theorem time (unit : Nat) :
    KeyTime (keys places V) unit (bound h (count m q h) p * unit) ∧
    EncTime (cipher places V) unit (bound h (count m q h) p * unit) ∧
    OutTime (output places V) unit (bound h (count m q h) p * unit) :=
  ⟨fun _ _ _ _ _ ↦ Nat.mul_le_mul_right _ (keys_steps places ok _ _ _ _ _),
   fun _ _ _ _ ↦ Nat.mul_le_mul_right _ (cipher_steps places ok _ _ _ _),
   fun _ _ ↦ Nat.mul_le_mul_right _ (output_steps places ok _ _)⟩

end OriginalCode

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Meter
