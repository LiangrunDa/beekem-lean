module

public import Proofs.BeeKEM.PPT.Frontier.MachinePlayer

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Select.Meter (Actor)
open Phase.Private Phase.Private.Window

namespace Machine

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {M n i z : Nat} {A : Type} {enc : A ↪ Word}

open Inspect (qTag qTag_time)
open TreeStack (size_unary size_pair)

def drive (a : Program) (m : Nat → Nat) : Driver where
  boot w := memory (qTag w) (beginAt a w)
  move x := if left (right x) = [true] then
    command requestCode (parse (m (qTag x)) (a.driver.move (right (right (right x)))))
    else (true,false,[])
  resume x :=
    let w := x.1
    let old := right (right w)
    if left (right w) = [true] then
      memory (qTag w) (store a (max (qTag old) x.2.length) (a.driver.resume (right old,x.2)))
    else memory (qTag w) none

theorem memory_time (a : Program) {j n : A → Nat} {w : A → Word}
    (hj : ComputableInPolyTime j enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ memory (j x) (store a (n x) (w x))) enc encBits := by
  have u : ComputableInPolyTime encUnary encUnary encBits := of_eq fun _ ↦ rfl
  exact pair_time (u.comp hj) (store_time a hn hw)

variable {R : Type} (a : Program) (m : Nat → Nat)

theorem start_le (t g w : Word) : z ≤ (clientInput z t g w).length := by
  simp only [clientInput,size_pair,size_unary]
  omega

theorem boot (t g w : Word) : (drive a m).boot (clientInput z t g w) =
    memory z (beginAt a (clientInput z t g w)) := by
  simp only [drive,clientInput,qTag,left_pair,size_unary]

theorem read_z (s : Cell) : qTag (memory z s) = z := by
  rw [qTag,memory,left_pair,size_unary]

theorem move (s : Cell) :
    (drive a m).move (memory z s) = command requestCode (decideAt a (m z) s) := by
  simp only [drive]
  rw [read_z]
  rcases s with _ | ⟨n,w⟩
  · simp [memory,modeState,maybeCode,absent,right_pair,left_pair,decideAt,command]
  simp only [memory,modeState,maybeCode,present,right_pair,left_pair,ite_true,id_eq,decideAt]

theorem resume (s : Cell) (y : Word) :
    (drive a m).resume (memory z s,y) = memory z (next a s y) := by
  rcases s with _ | ⟨n,w⟩
  · simp [drive,memory,modeState,maybeCode,absent,right_pair,left_pair,qTag,next]
  simp only [drive,memory,modeState,maybeCode,present,right_pair,left_pair,qTag,ite_true,
    id_eq,size_unary,next]

theorem acts (z : Nat) (t g : Word) (reply : R → Word) (d : Nat) :
    let start := fun y ↦ clientInput z t g (reply y)
    Acts (drive a m) (policy a (m z) start reply) requestCode start reply
      (memory z) d (space a) := by
  intro start
  refine ⟨fun y ↦ boot a m t g _,fun _ s _ _ ↦ move a m s,
    fun _ s _ _ _ _ y ↦ resume a m s _,?_⟩
  intro n i s live le
  clear le
  apply size live
  induction live with
  | boot y le => exact (start_le t g (reply y)).trans le
  | after _ _ _ _ ih => exact ih

end Machine

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
