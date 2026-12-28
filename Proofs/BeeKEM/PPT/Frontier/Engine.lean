module

public import Proofs.BeeKEM.PPT.Frontier.Batch
public import Proofs.BeeKEM.PPT.Interaction
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Wide.Select.Meter (Actor)

variable {I Y : Type} {input : I ↪ Word} {output : Y ↪ Word}

structure Driver where
  boot : Word → Word
  move : Word → Bool × Bool × Word
  resume : Word × Word → Word

structure Driver.Time (A : Driver) : Prop where
  boot : ComputableInPolyTime A.boot encBits encBits
  move : ComputableInPolyTime A.move encBits (encProd encBool (encProd encBool encBits))
  resume : ComputableInPolyTime A.resume (encProd encBits encBits) encBits

structure Service (I Y : Type) where
  count : I → Nat
  start : I → Word × Word
  call : (I × Word) × Word → Word × Word
  emit : (I × Word) × Bool → Y

structure Service.Time (B : Service I Y) (input : I ↪ Word) (output : Y ↪ Word) : Prop where
  count : ComputableInPolyTime B.count input encUnary
  start : ComputableInPolyTime B.start input (encProd encBits encBits)
  call : ComputableInPolyTime B.call (encProd (encProd input encBits) encBits)
    (encProd encBits encBits)
  emit : ComputableInPolyTime B.emit (encProd (encProd input encBits) encBool) output

def capacity (input : I ↪ Word) (c d : Nat) (x : I) : Nat := c * ((input x).length + 1) ^ d

theorem capacity_time (input : I ↪ Word) (c d : Nat) :
    ComputableInPolyTime (capacity input c d) input encUnary :=
  unary_mul' (.const c) ((unary_pow d).comp (unary_add' (encoding_length input) (.const 1)))

theorem take_time {f : I → Word} {n : I → Nat} (hf : ComputableInPolyTime f input encBits)
    (hn : ComputableInPolyTime n input encUnary) :
    ComputableInPolyTime (fun x ↦ (f x).take (n x)) input encBits :=
  (bits_encList_polyTime encBool).2.comp
    ((takeUnary encBool).comp (((bits_encList_polyTime encBool).1.comp hf).prod hn))

namespace Service

variable (B : Service I Y) (A : Driver)

def initial (x : I) : Word := frame ((B.start x).1, A.boot (B.start x).2)

def advance (x : I) (s : Word) : Word :=
  let u := unpair s
  let m := A.move u.2
  if m.1 then s else
    let a := B.call ((x,u.1),m.2.2)
    frame (a.1,A.resume (u.2,a.2))

def result (x : I) (s : Word) : Y :=
  let u := unpair s
  let m := A.move u.2
  B.emit ((x,u.1),m.1 && m.2.1)

def trace (input : I ↪ Word) (c d : Nat) (x : I) (i : Nat) : Word :=
  (fun s ↦ (B.advance A x s).take (capacity input c d x))^[i]
    ((B.initial A x).take (capacity input c d x))

def run (input : I ↪ Word) (c d : Nat) (x : I) : Y :=
  B.result A x (B.trace A input c d x (B.count x))

theorem trace_length (input : I ↪ Word) (c d : Nat) (x : I) (i : Nat) :
    (B.trace A input c d x i).length ≤ capacity input c d x := by
  cases i with
  | zero => exact List.length_take_le _ _
  | succ i =>
    unfold trace
    rw [Function.iterate_succ_apply']
    exact List.length_take_le _ _

variable {B A}

theorem Time.run (hB : B.Time input output) (hA : A.Time) (c d : Nat) :
    ComputableInPolyTime (B.run A input c d) input output := by
  have cap := capacity_time input c d
  have init := frame_time.comp (hB.start.fst'.prod (hA.boot.comp hB.start.snd'))
  have par := ComputableInPolyTime.fst input encBits
  have st := ComputableInPolyTime.snd input encBits
  have dec := unpair_time.comp st
  have move := hA.move.comp dec.snd'
  have head := par.prod dec.fst'
  have act := hB.call.comp (head.prod move.snd'.snd')
  have update := frame_time.comp (act.fst'.prod (hA.resume.comp (dec.snd'.prod act.snd')))
  have loop := take_time (move.fst'.ite st update) (cap.comp par)
  have done := hB.emit.comp (head.prod (bool_and' move.fst' move.snd'.fst'))
  have steps : ComputableInPolyTime (fun x ↦ B.trace A input c d x (B.count x)) input encBits :=
    iterateWith (step := fun x s ↦ (B.advance A x s).take (capacity input c d x))
      id' hB.count (take_time init cap) loop
      (PolyBounded.of_forall_le c d (fun _ ↦ le_rfl))
      (fun x i _ ↦ B.trace_length A input c d x i)
  exact done.comp (id'.prod steps)

end Service

end Proofs.BeeKEM.Security.PPT.Frontier
