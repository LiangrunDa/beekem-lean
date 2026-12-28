module

public import Proofs.BeeKEMVariants.D1.Index.DirectoryWire

@[expose] public section

namespace BeeKEMVariants.Dynamic.Directory.Wire

open Proofs.BeeKEM.Security.PPT (Word)
open Proofs.BeeKEM.Variants.C1.Head.LocalName
open D1Wire.Meta

structure Piece where
  data : Word
  rest : Word
  used : Nat

def cut : Word → Piece
  | [] => ⟨[],[],0⟩
  | [true] => ⟨[true],[],1⟩
  | false :: tail => ⟨[false],tail,1⟩
  | true :: b :: tail =>
    let more := cut tail
    ⟨true :: b :: more.data,more.rest,more.used+2⟩

theorem cut_bits (bits tail : Word) :
    cut (putDigits bits ++ tail) = ⟨putDigits bits,tail,(putDigits bits).length⟩ := by
  induction bits with
  | nil => rfl
  | cons b bs ih => rw [putDigits,List.cons_append,List.cons_append,cut,ih]; rfl

theorem cut_field (v : Nat) (tail : Word) :
    cut (binary.put v ++ tail) = ⟨binary.put v,tail,width v⟩ := by
  rw [← binary_length]
  exact cut_bits _ _

variable {M : Nat} {i : Nat} {s : Book} {y : Fin M}

structure Address where
  user : Bits
  serial : Bits
  rest : Word
  frames : Nat

def addressAt (aux : Bool) (u : Word) : Address :=
  let a := cut u
  let b := cut a.rest
  ⟨a.data.toArray,(aux :: b.data).toArray,b.rest,3*(a.used+b.used)+3⟩

def nameBits (x : Fin M) (n : Name (Fin M)) := ((address x).put n).flatMap binary.put

theorem addressAt_real (x : Fin M) (n : Name (Fin M)) (tail : Word) :
    addressAt false (nameBits x n ++ tail) =
    ⟨person n.1,label (.inl n),tail,3*weight (.inl n)⟩ := by
  change addressAt false ((binary.put n.1.val ++ (binary.put n.2 ++ [])) ++ tail) = _
  simp only [addressAt,List.append_nil,List.append_assoc,cut_field,
    person,label,weight,signer,serial]
  congr 1
  omega

theorem addressAt_aux (x : Fin M) (n : Name (Fin M)) (tail : Word) :
    addressAt true (nameBits x n ++ tail) =
    ⟨person n.1,label (.inr n),tail,3*weight (.inr n)⟩ := by
  change addressAt true ((binary.put n.1.val ++ (binary.put n.2 ++ [])) ++ tail) = _
  simp only [addressAt,List.append_nil,List.append_assoc,cut_field,
    person,label,weight,signer,serial]
  congr 1
  omega

def pointerName : Ptr (Fin M) → Name (Fin M)
  | .inl a | .inr a => a

def auxiliary : Ptr (Fin M) → Bool
  | .inl _ => false
  | .inr _ => true

theorem direct (x : Fin M) (p : Ptr (Fin M)) (tail : Word) (s : Book) :
    let a := addressAt (auxiliary p) (nameBits x (pointerName p) ++ tail)
    s.query a.user a.serial = s.search p ∧ s.reserve a.user a.serial = s.openName p ∧
      a.rest = tail ∧ a.frames = 3*weight p := by
  cases p with
  | inl n =>
    simp only [auxiliary,pointerName,addressAt_real]
    exact ⟨rfl,rfl,trivial,trivial⟩
  | inr n =>
    simp only [auxiliary,pointerName,addressAt_aux]
    exact ⟨rfl,rfl,trivial,trivial⟩

structure Child where
  ticket : Book.Result
  rest : Word
  frames : Nat

def referenceAt (s : Book) (i : Nat) (u : Word) : Child :=
  match u with
  | false :: tail =>
    let a := addressAt false tail
    ⟨s.reserve a.user a.serial,a.rest,a.frames+1⟩
  | _ =>
    let n := cut (u.drop 3)
    ⟨s.reserveAt i (true :: n.data).toArray,n.rest,3*n.used+6⟩

def referenceBits (x : Fin M) (r : Ref (Fin M)) := ((reference x).put r).flatMap binary.put

theorem referenceAt_eq (x : Fin M) (s : Book) (i : Nat) (r : Ref (Fin M)) (tail : Word) :
    let out := referenceAt s i (referenceBits x r ++ tail)
    out.ticket = s.follow i r ∧ out.rest = tail ∧ out.frames ≤ 3*refBits r + 3 := by
  cases r with
  | inl a =>
    change let out := referenceAt s i ((false :: nameBits x a) ++ tail)
           out.ticket = _ ∧ out.rest = _ ∧ out.frames ≤ _
    simp only [List.cons_append,referenceAt,addressAt_real,refBits]
    exact ⟨rfl,trivial,by omega⟩
  | inr n =>
    have eq : referenceBits x (.inr n) = true :: true :: false :: binary.put n := by
      change binary.put 1 ++ (binary.put n ++ []) = _
      rw [List.append_nil]
      rfl
    simp only [eq,List.cons_append,referenceAt,List.drop_succ_cons,List.drop_zero,
      cut_field,refBits]
    exact ⟨rfl,trivial,by omega⟩

end BeeKEMVariants.Dynamic.Directory.Wire
