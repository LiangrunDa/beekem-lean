module

public import Proofs.BeeKEM.PPT.Frontier.LayerObserveBase

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels (Groups Trials Profile)
open Live.Wide.Select.Levels.Meter (Place source)
open Live.Wide.Select.Levels.Meter
open AllowedTargets (combine)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Oracle
open scoped ENNReal
open Cslib Turing.MultiTapeTM ComputableInPolyTime

namespace Layers

variable {P : Nat → Suite} {bits m q r L : Nat → Nat} {S : Setup P bits}
    {W : Wire P} {p : Inputs S W m q r}
local notation "H" => Varying.height q
local notation "N" => sizes m q (Varying.height q)

def FlexBody (S : Setup P bits) (W : Wire P) (D : FlexSheets P bits m q H L) : Prop :=
  KeyBody (Wire.keyInput S W frame) (flexShare S D) ∧
  CipherBody S W.ciphertext (flexEnc S D)

theorem flexBody {D : FlexSheets P bits m q H L}
    (b : Boxes p) (pos : ComputableInPolyTime (width L q) encUnary encNat)
    (key : KeyBatch p p.tagged (n := (fun z ↦ N z + 1))
      (fun z k ↦ DerivedCode.keys (D z k).places (D z k).device))
    (cipher : CipherBatch S W p.tagged (n := N)
      (fun z k ↦ DerivedCode.cipher (D z k).places (D z k).device)) :
    FlexBody S W D := by
  let empty := fun z (_ : Nat) a ↦ Trials.eval (L z) (q z+1) (H z) a (fun _ _ _ ↦ false)
  refine ⟨(key.single pos (unary_add' p.size.size (.const 1)) (fun _ ↦ Nat.succ_pos _) empty).compile,
    (cipher.single (p := p) b.time b.ok pos empty).compile (pad_time p.size p.good)⟩

def RawBody (S : Setup P bits) (W : Wire P) (D : RawSheets P bits m q H L) : Prop :=
  KeyBody (Wire.keyInput S W frame) (rawShare S D) ∧
  CipherBody S W.ciphertext (rawEnc S D) ∧
  RootBody (W.rootInput bits frame) (rawExpose S D)

theorem rawBody {D : RawSheets P bits m q H L}
    (b : Boxes p) (pos : ComputableInPolyTime (width L q) encUnary encNat)
    (key : KeyBatch p p.original (n := (N))
      (fun z k ↦ OriginalCode.keys (D z k).places (D z k).device))
    (cipher : CipherBatch S W p.original (n := N)
      (fun z k ↦ OriginalCode.cipher (D z k).places (D z k).device))
    (out : RootBatch (bits := bits) W (p.side pos)
      (fun z k ↦ OriginalCode.output (D z k).places (D z k).device)) :
    RawBody S W D := by
  let empty := fun z (_ : Nat) a ↦ Trials.eval (L z) (q z+1) (H z) a (fun _ _ _ ↦ false)
  refine ⟨(key.single pos p.size.size (size_positive _ _ _) empty).compile,
    (cipher.single (p := p) b.time b.ok pos empty).compile (pad_time p.size p.good),
    out.single.compile⟩

end Layers

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
