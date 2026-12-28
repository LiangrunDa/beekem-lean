module

public import Proofs.BeeKEM.PPT.Frontier.Batch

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

variable (p : Inputs S W m q r) (pos : ComputableInPolyTime Q encUnary encNat)

def Inputs.side : Source (publicTape S.T bits m q (Varying.height q) Q) :=
  let sample := p.pool.both (p.publicKeys.vector p.size.size)
  let tail := (sample.both ((Source.bits p.size.secret).vector p.size.height)).both p.extra
  (Source.address pos p.size.height).both tail

abbrev BatchRoot (P : Nat → Suite) (bits : Nat → Nat) (X : Nat → Type) :=
  ∀ z, Nat → Batch.Root.Output (P z) (bits z) → X z → Cost.Tick Bool

def RootBatch (W : Wire P) (src : Source G) (F : BatchRoot P bits X) : Prop :=
  ∃ f, StepTime f ∧ ∀ z k (y : Batch.Root.Output (P z) (bits z)) s,
    f (((z,k),frame (W.pk z y.1,W.rootInput bits frame z y.2.1 y.2.2)),src.code z s) =
      (F z k y s).value

def joinRoot (f : Step) : Step := fun x ↦
  f ((x.1.1,frame ((unpair x.2).2,x.1.2)),(unpair x.2).1)

theorem joinRoot_time {f : Step} (time : StepTime f) : StepTime (joinRoot f) := by
  let params := encProd encUnary encUnary
  let front := encProd params encBits
  have head := ComputableInPolyTime.fst front encBits
  have zk := (ComputableInPolyTime.fst params encBits).comp head
  have y := (ComputableInPolyTime.snd params encBits).comp head
  have side := unpair_time.comp (ComputableInPolyTime.snd front encBits)
  unfold StepTime at time
  exact time.comp ((zk.prod (frame_time.comp (side.snd'.prod y))).prod side.fst')

variable {p pos}

theorem RootBatch.single
    {F : BatchRoot P bits (Raw.PublicSide P (Plain.Tapes P bits m q (Varying.height q))
      bits (Varying.height q) (sizes m q (Varying.height q)))}
    (work : RootBatch W (p.side pos) F) :
    RootWork (p.publicSamples pos) (W.rootInput bits frame)
      (fun z k x y b ↦ F z k (x.2,y,b) x.1) := by
  obtain ⟨f,time,ok⟩ := work
  refine ⟨joinRoot f,joinRoot_time time,?_⟩
  intro z k i y b
  let x := (Original.publicSamples S.T bits m q (Varying.height q) Q z).get i
  change joinRoot f (((z,k),W.rootInput bits frame z y b),
    frame ((p.side pos).code z x.1,W.pk z x.2)) = _
  simp only [joinRoot,unpair_frame]
  exact ok z k (x.2,y,b) x.1

end Proofs.BeeKEM.Security.PPT.Frontier
