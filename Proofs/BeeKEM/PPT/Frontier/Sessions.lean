module

public import Proofs.BeeKEM.PPT.Frontier.Trial
public import Proofs.BeeKEM.PPT.Frontier.Deterministic

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Wide.Select.Meter (Actor)

variable {I Y : Type} {input : I ↪ Word} {output : Y ↪ Word}

structure Session (input : I ↪ Word) (output : Y ↪ Word) where
  system : Service I Y
  time : system.Time input output
  c : Nat
  d : Nat

namespace Session

variable (run : Session input output) (a : Driver)

def Implements (x : I) (y : Y) : Prop :=
  ∃ e : Trial Y, e.Faithful a run.system x ∧ e.Fits input x run.c run.d (run.system.count x) ∧
    e.value (run.system.count x) = y

def apply (x : I) := run.system.run a input run.c run.d x

theorem poly (ha : a.Time) : ComputableInPolyTime (run.apply a) input output :=
  run.time.run ha _ _

variable {run a}

theorem Implements.value {x : I} {y : Y} (h : run.Implements a x y) : run.apply a x = y := by
  obtain ⟨e,ok,size,rfl⟩ := h
  exact ok.run size

end Session

abbrev CheckSession := Session
  (encProd (encProd (encProd encUnary encUnary) encBits) encBits) encBool

abbrev OpenSession := Session
  (encProd (encProd encUnary encUnary) encBits) (encProd encBits encBits)

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Phase.Learning.Meter (Generator)

variable {P : Nat → Suite} {bits m q r Q n : Nat → Nat}
    {X : Nat → Type} {G : ∀ z, Generator (X z)} {S : Setup P bits} {W : Wire P}

def KeySessions (a : Driver) (p : Inputs S W m q r) (src : Source G) (F : BatchKey P X n) : Prop :=
  ∃ u : CheckSession, ∀ z k i s y c v,
    u.Implements a (((z,k),extras p z c v),localInput src W z i s y) (F z k i s y c v).value

def CipherSessions (a : Driver) (S : Setup P bits) (W : Wire P) (src : Source G)
    (F : BatchSend P X n) : Prop :=
  ∃ (u : OpenSession) (v : CheckSession),
    (∀ z k i s y, u.Implements a ((z,k),localInput src W z i s y) (queryPair S z (F z k i s y))) ∧
    (∀ z k i s y (cts : Fin (n z) → (P z).CT),
      v.Implements a (((z,k),encList encBits (List.ofFn fun j ↦ W.ct z (cts j))),
        localInput src W z i s y) (queryBit (F z k i s y) cts))

def RootSessions (a : Driver) (W : Wire P) (src : Source G) (F : BatchRoot P bits X) : Prop :=
  ∃ u : CheckSession, ∀ z k (y : Batch.Root.Output (P z) (bits z)) s,
    u.Implements a (((z,k),frame (W.pk z y.1,W.rootInput bits frame z y.2.1 y.2.2)),src.code z s)
      (F z k y s).value

variable {p : Inputs S W m q r} {src : Source G} {a : Driver}

theorem KeySessions.compile {F : BatchKey P X n} (w : KeySessions a p src F)
    (ha : a.Time) : KeyBatch p src F := by
  obtain ⟨u,ok⟩ := w
  exact ⟨u.apply a,u.poly a ha,fun z k i s y c v ↦ (ok z k i s y c v).value⟩

theorem CipherSessions.compile {F : BatchSend P X n} (w : CipherSessions a S W src F)
    (ha : a.Time) : CipherBatch S W src F := by
  obtain ⟨u,v,first,last⟩ := w
  exact ⟨u.apply a,v.apply a,u.poly a ha,v.poly a ha,fun z k i s y ↦ (first z k i s y).value,
    fun z k i s y cts ↦ (last z k i s y cts).value⟩

theorem RootSessions.compile {F : BatchRoot P bits X} (w : RootSessions a W src F)
    (ha : a.Time) : RootBatch W src F := by
  obtain ⟨u,ok⟩ := w
  exact ⟨u.apply a,u.poly a ha,fun z k y s ↦ (ok z k y s).value⟩

section
variable {D : Flex.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
    (sizes m q (Varying.height q)) Q} {V : Flex.Machine.Devices D}

def FlexSessions (a : Driver) (p : Inputs S W m q r) (V : Flex.Machine.Devices D) : Prop :=
  KeySessions a p p.tagged (n := fun z ↦ sizes m q (Varying.height q) z + 1)
    (fun z k ↦ Flex.Machine.hk (V z k)) ∧
  CipherSessions a S W p.tagged (n := sizes m q (Varying.height q))
    (fun z k ↦ Flex.Machine.se (V z k))

theorem FlexSessions.compile (w : FlexSessions a p V) (ha : a.Time) (box : Boxes p)
    (pos : ComputableInPolyTime Q encUnary encNat) : FlexWork p pos V :=
  FlexBatch.compile ⟨w.1.compile ha,w.2.compile ha⟩ box pos
end

section
variable {D : Direct.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
    (sizes m q (Varying.height q)) Q} {V : Compile.Original.Devices D}
    {pos : ComputableInPolyTime Q encUnary encNat}

def RawSessions (a : Driver) (p : Inputs S W m q r) (pos : ComputableInPolyTime Q encUnary encNat)
    (V : Compile.Original.Devices D) : Prop :=
  KeySessions a p p.original (n := sizes m q (Varying.height q))
    (fun z k ↦ Raw.Machine.hk (V z k)) ∧
  CipherSessions a S W p.original (n := sizes m q (Varying.height q))
    (fun z k ↦ Raw.Machine.se (V z k)) ∧
  RootSessions (bits := bits) a W (p.side pos) (fun z k ↦ Raw.Machine.out (V z k))

theorem RawSessions.compile (w : RawSessions a p pos V) (ha : a.Time) (box : Boxes p) :
    RawWork p pos V :=
  RawBatch.compile ⟨w.1.compile ha,w.2.1.compile ha,w.2.2.compile ha⟩ box
end

end Proofs.BeeKEM.Security.PPT.Frontier
