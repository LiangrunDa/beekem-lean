module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCheck

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire Directory

variable {M : ℕ}

def copy (a : Bits) : Word → Codec.Meter Bits
  | [] => ⟨a,1⟩
  | b :: bs =>
    let more := copy (a.push b) bs
    ⟨more.val,more.ticks+7⟩

theorem copy_eq (a : Bits) (u : Word) :
    (copy a u).val.toList = a.toList ++ u ∧ (copy a u).ticks = 7*u.length+1 := by
  induction u generalizing a with
  | nil => simp [copy]
  | cons b bs ih =>
    obtain ⟨hit,cost⟩ := ih (a.push b)
    simp only [copy,hit,cost,Array.toList_push,List.append_assoc,List.singleton_append,List.length_cons]
    exact ⟨trivial,by omega⟩

inductive Room (n : ℕ) : Bits → Word → Prop
  | stop {a : Bits} (space : a.size ≤ n) : Room n a []
  | next {a : Bits} {b : Bool} {bs : Word} (space : a.size < n)
      (rest : Room n (a.push b) bs) : Room n a (b :: bs)

theorem copy_room (a : Bits) (u : Word) (n : ℕ) (space : a.size+u.length ≤ n) :
    Room n a u := by
  induction u generalizing a with
  | nil => exact .stop space
  | cons b bs ih =>
    rw [List.length_cons] at space
    exact .next (by omega) (ih _ (by rw [Array.size_push]; omega))

def buffer (u : Word) : Codec.Meter Bits :=
  let n := Codec.size u
  let a := copy (Array.emptyWithCapacity n.val) u
  ⟨a.val,n.ticks+a.ticks+2*n.val+5⟩

theorem buffered (u : Word) :
    (buffer u).val = u.toArray ∧ (buffer u).ticks = 13*u.length+7 ∧
    Room (Codec.size u).val (Array.emptyWithCapacity (Codec.size u).val) u := by
  have eq := copy_eq (Array.emptyWithCapacity u.length) u
  simp only [buffer,Codec.size_val,Codec.size_cost,eq.2]
  refine ⟨Array.toList_inj.mp ?_, by omega, copy_room _ _ _ (by simp)⟩
  rw [eq.1]
  simp

def build (flag : Option Bool) (n : ℕ) : Codec.Meter Bits :=
  let a := Codec.sendNumber n []
  let bits := match flag with | none => a.val | some b => b :: a.val
  let out := buffer bits
  ⟨out.val,a.ticks+out.ticks+4⟩

theorem build_eq (flag : Option Bool) (n : ℕ) :
    (build flag n).val = (flag.toList ++ Meta.binary.put n).toArray ∧
      (build flag n).ticks ≤ 28*(flag.toList.length+Meta.width n) := by
  obtain ⟨eq,time,_⟩ := Codec.numbers_spec n []
  rw [List.append_nil] at eq
  cases flag <;>
    simp only [build,eq,time,(buffered _).1,(buffered _).2,List.length_cons,Meta.binary_length,
      Meta.width,Option.toList_none,Option.toList_some,List.nil_append,List.singleton_append,
      List.length_nil] <;> exact ⟨trivial,by omega⟩

def personKey (x : Fin M) := build none x.val
def labelKey (p : Id M) := build (some (Wire.auxiliary p)) (serial p)

theorem personKey_eq (x : Fin M) :
    (personKey x).val = person x ∧ (personKey x).ticks ≤ 28*Meta.width x.val := by
  simpa only [personKey,person,Option.toList_none,List.nil_append,List.length_nil,Nat.zero_add]
    using build_eq none x.val

theorem labelKey_eq (p : Id M) :
    (labelKey p).val = label p ∧ (labelKey p).ticks ≤ 28*(1+Meta.width (serial p)) := by
  cases p with
  | inl a => exact build_eq (some false) a.2
  | inr a => exact build_eq (some true) a.2

def nameKey (p : Id M) : Codec.Meter (Bits × Bits) :=
  let a := personKey (signer p)
  let b := labelKey p
  ⟨(a.val,b.val),a.ticks+b.ticks+2⟩

theorem nameKey_eq (p : Id M) :
    (nameKey p).val = (person (signer p),label p) ∧ (nameKey p).ticks ≤ 30*weight p := by
  obtain ⟨x,u⟩ := personKey_eq (signer p)
  obtain ⟨y,v⟩ := labelKey_eq p
  exact ⟨congrArg₂ Prod.mk x y,by dsimp only [nameKey,weight]; omega⟩

end BeeKEMVariants.Dynamic.Delivery
