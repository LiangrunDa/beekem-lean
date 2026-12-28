module

public import Proofs.BeeKEM.PPT.Frontier.BatchKey
public import Proofs.BeeKEM.PPT.Frontier.BatchCipher
public import Proofs.BeeKEM.PPT.Frontier.BatchRoot
public import Proofs.BeeKEM.PPT.Frontier.Paths
public import Proofs.BeeKEM.PPT.Frontier.Averaged

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open Live Live.Wide
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning.Meter (Generator)
open Flex.Machine (Address)
open Oracle Oracle.RandomBits
open ComputableInPolyTime

variable {P : Nat → Suite} {bits m q r Q n : Nat → Nat}
    {X : Nat → Type} {G : ∀ z, Generator (X z)} {S : Setup P bits} {W : Wire P}

open Live.Wide.Select Live.Wide.Select.Common

structure Boxes (p : Inputs S W m q r) where
  encrypt : Seal
  time : SealTime encrypt
  ok : SealCorrect S W p.coin encrypt

variable {p : Inputs S W m q r} {pos : ComputableInPolyTime Q encUnary encNat}

section
variable {D : Flex.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
    (sizes m q (Varying.height q)) Q} {V : Flex.Machine.Devices D}

def FlexBatch (p : Inputs S W m q r) (V : Flex.Machine.Devices D) : Prop :=
  KeyBatch p p.tagged (n := fun z ↦ sizes m q (Varying.height q) z + 1)
    (fun z k ↦ Flex.Machine.hk (V z k)) ∧
  CipherBatch S W p.tagged (n := sizes m q (Varying.height q))
    (fun z k ↦ Flex.Machine.se (V z k))

theorem FlexBatch.compile (work : FlexBatch p V) (box : Boxes p)
    (pos : ComputableInPolyTime Q encUnary encNat) : FlexWork p pos V := by
  let empty z k a := Flex.Machine.execute (D z k) a (fun _ _ ↦ false)
  exact ⟨work.1.single pos (unary_add' p.size.size (.const 1)) (fun _ ↦ Nat.succ_pos _) empty,
    work.2.single (p := p) box.time box.ok pos empty⟩
end

section
variable {D : Direct.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
    (sizes m q (Varying.height q)) Q} {V : Compile.Original.Devices D}

def RawBatch (p : Inputs S W m q r) (pos : ComputableInPolyTime Q encUnary encNat)
    (V : Compile.Original.Devices D) : Prop :=
  KeyBatch p p.original (n := sizes m q (Varying.height q))
    (fun z k ↦ Raw.Machine.hk (V z k)) ∧
  CipherBatch S W p.original (n := sizes m q (Varying.height q))
    (fun z k ↦ Raw.Machine.se (V z k)) ∧
  RootBatch (bits := bits) W (p.side pos) (fun z k ↦ Raw.Machine.out (V z k))

theorem RawBatch.compile (work : RawBatch p pos V) (box : Boxes p) : RawWork p pos V := by
  let empty z k a := Raw.Machine.execute (D z k) a (fun _ _ ↦ false)
  exact ⟨work.1.single pos p.size.size (size_positive _ _ _) empty,
    work.2.1.single (p := p) box.time box.ok pos empty,
    work.2.2.single⟩
end

end Proofs.BeeKEM.Security.PPT.Frontier
