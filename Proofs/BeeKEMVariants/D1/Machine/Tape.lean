module

public import Proofs.BeeKEMVariants.D1.Wire.EntropyBits

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Tape

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT D1Wire D1Wire.Entropy

variable {d : Finset ℕ} {live : Bool} {n b : ℕ}

variable {α : Type}

structure Triple (σ : Type) where
  id : ℕ
  key : List σ
  left : List σ
  right : List σ

structure Bundle (σ : Type) where
  own : List σ
  rows : List (Triple σ)
  last : List σ
  word : List σ

abbrev Row := Triple Bool
abbrev Batch := Bundle Bool

structure Read (α : Type) where
  value : α
  stop : ℕ
  ticks : ℕ

def pull (u : ℕ → α) : ℕ → ℕ → Read (List α)
  | a,0 => ⟨[],a,1⟩
  | a,n+1 =>
    let v := u a
    let r := pull u (a+1) n
    ⟨v::r.value,r.stop,r.ticks+4⟩

def optional (u : ℕ → α) (a n : ℕ) (live : Bool) :=
  if live then pull u a n else ⟨[],a,1⟩

def triple (u : ℕ → α) (a n i : ℕ) : Read (Triple α) :=
  let k := pull u a n
  let l := pull u k.stop n
  let r := pull u l.stop n
  ⟨⟨i,k.value,l.value,r.value⟩,r.stop,k.ticks+l.ticks+r.ticks+6⟩

def scan (u : ℕ → α) (n : ℕ) : ℕ → List ℕ → Read (List (Triple α))
  | a,[] => ⟨[],a,1⟩
  | a,i::is =>
    let w := triple u a n i
    let t := scan u n w.stop is
    ⟨w.value::t.value,t.stop,w.ticks+t.ticks+5⟩

def readAt (n b : ℕ) (live : Bool) (is : List ℕ) (u : ℕ → α) (a : ℕ) : Read (Bundle α) :=
  let x := optional u a n live
  let r := scan u n x.stop is
  let y := optional u r.stop n live
  let w := optional u y.stop b live
  ⟨⟨x.value,r.value,y.value,w.value⟩,w.stop,x.ticks+r.ticks+y.ticks+w.ticks+12⟩

def split (n b : ℕ) (live : Bool) (is : List ℕ) (u : ℕ → Bool) : Read Batch :=
  readAt n b live is u 0

def Triple.bits (w : Triple α) := w.key ++ w.left ++ w.right

def Bundle.bits (w : Bundle α) := w.own ++ w.rows.flatMap Triple.bits ++ w.last ++ w.word

def length (n b : ℕ) (live : Bool) (is : List ℕ) : ℕ :=
  (3*is.length+2*live.toNat)*n + live.toNat*b

def rowOf (t : Coins n b) (i : ℕ) : Row :=
  ⟨i,List.ofFn (t.key i),List.ofFn (t.temp i false),List.ofFn (t.temp i true)⟩

def describe (live : Bool) (is : List ℕ) (t : Coins n b) : Batch :=
  ⟨if live then List.ofFn t.own else [],
    is.map (rowOf t),
    if live then List.ofFn t.last else [],
    if live then List.ofFn t.word else []⟩

end BeeKEMVariants.Dynamic.D1Tape
