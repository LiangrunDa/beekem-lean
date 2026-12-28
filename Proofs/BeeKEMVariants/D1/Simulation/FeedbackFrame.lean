module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackSites

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

open D1Wire

abbrev SignInput := ℕ × Word × ℕ × Word

def signCode := encProd encUnary (encProd encBits (encProd encUnary encBits))

structure Labels where
  group : ℕ → Word
  sign : SignInput → Word
  group_time : ComputableInPolyTime group encUnary encBits
  sign_time : ComputableInPolyTime sign signCode encBits

def abstractLabels (group : Word) : Labels where
  group _ := group
  sign _ := []
  group_time := .const _
  sign_time := .const _

namespace Frame

def digits (w : Word) := w.flatMap (fun b ↦ [true,b]) ++ [false]

theorem digits_eq (w : Word) : digits w = Meta.putDigits w := by
  induction w with
  | nil => rfl
  | cons b bs ih => exact congrArg (fun t ↦ true :: b :: t) ih

def prefixWord (group : Word) (xs : List ℕ) :=
  true :: (Meta.binary.put group.length ++ group ++ Meta.numbers.put xs)

def sign (g : Labels) (z : ℕ) (seed : Word) (j : ℕ) (xs : List ℕ) (data : Word) :=
  g.sign (z,seed,j,prefixWord (g.group z) xs ++ data)

def write (g : Labels) (z : ℕ) (seed : Word) (j : ℕ) (xs : List ℕ) (data : Word) :=
  let tag := sign g z seed j xs data
  Meta.binary.put tag.length ++ (prefixWord (g.group z) xs ++ data) ++ tag

def tag (g : Labels) (z : ℕ) (seed : Word) (j : ℕ)
    (anchor : Fin M) (info : Meta.Record (Fin M)) (bytes : Word) :=
  g.sign (z,seed,j,Meta.signed anchor ⟨g.group z,info,bytes,[]⟩)

theorem prefix_eq (group : Word) (anchor : Fin M) (info : Meta.Record (Fin M)) :
    prefixWord group ((Meta.fields anchor).put info) = Meta.header anchor group info := by
  have blob : Meta.blob.put group = Meta.binary.put group.length ++ group := by
    change Meta.binary.put group.length ++ group.flatMap (fun b ↦ [b]) = _
    simp
  change true :: (_ ++ _ ++ _) = true :: (Meta.blob.put group ++ _)
  rw [blob]
  rfl

theorem write_eq (g : Labels) (z : ℕ) (seed : Word) (j : ℕ)
    (anchor : Fin M) (info : Meta.Record (Fin M)) (bytes : Word) :
    write g z seed j ((Meta.fields anchor).put info) bytes =
      Meta.encode anchor ⟨g.group z,info,bytes,tag g z seed j anchor info bytes⟩ := by
  rw [write,sign,prefix_eq,Meta.encode_eq]
  rfl

section Time
variable {X : Type} {e : X ↪ Word} {z j : X → ℕ} {u v : X → Word} {ns : X → List ℕ}

@[fun_prop] theorem digits_time (hu : ComputableInPolyTime u e encBits) :
    ComputableInPolyTime (fun x ↦ digits (u x)) e encBits := by
  have b := ComputableInPolyTime.snd e encBool
  have map : ComputableInPolyTime (fun x : Bool ↦ [true,x]) encBool (encList encBool) :=
    of_finite _
  exact bitsAppend ((bits_encList_polyTime encBool).2.comp
    (flatMapWith (map.comp b) id' ((bits_encList_polyTime encBool).1.comp hu))) (.const [false])

@[fun_prop] theorem binary_time (hz : ComputableInPolyTime z e encUnary) :
    ComputableInPolyTime (fun x ↦ Meta.binary.put (z x)) e encBits := by
  have bit := (of_eq (encIn := encNat) (encOut := encBits) (f := Nat.bits) fun _ ↦ rfl).comp
    (unary_to_binary.comp hz)
  simp only [Meta.binary,← digits_eq]
  exact digits_time bit

@[fun_prop] theorem numbers_time (hl : ComputableInPolyTime ns e (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ Meta.numbers.put (ns x)) e encBits := by
  have n := ComputableInPolyTime.snd e encUnary
  have row := (bits_encList_polyTime encBool).1.comp (binary_time n)
  exact bitsAppend (binary_time (length_list' hl))
    ((bits_encList_polyTime encBool).2.comp (flatMapWith row id' hl))

@[fun_prop] theorem prefix_time (hu : ComputableInPolyTime u e encBits)
    (hl : ComputableInPolyTime ns e (encList encUnary)) :
    ComputableInPolyTime (fun x ↦ prefixWord (u x) (ns x)) e encBits :=
  bitsAppend (.const [true]) (bitsAppend (bitsAppend (binary_time (length_bits.comp hu)) hu)
    (numbers_time hl))

@[fun_prop] theorem write_time (g : Labels)
    (hz : ComputableInPolyTime z e encUnary) (hu : ComputableInPolyTime u e encBits)
    (hj : ComputableInPolyTime j e encUnary) (hl : ComputableInPolyTime ns e (encList encUnary))
    (hv : ComputableInPolyTime v e encBits) :
    ComputableInPolyTime (fun x ↦ write g (z x) (u x) (j x) (ns x) (v x)) e encBits := by
  have body := bitsAppend (prefix_time (g.group_time.comp hz) hl) hv
  have tag := g.sign_time.comp (hz.prod (hu.prod (hj.prod body)))
  exact bitsAppend (bitsAppend (binary_time (length_bits.comp tag)) body) tag

end Time
end Frame

end BeeKEMVariants.Dynamic.Feedback
