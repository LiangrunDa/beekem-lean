module

public import Proofs.BeeKEM.PPT.Frontier.MaskBits

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM
open ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open _root_.Proofs.BeeKEM.Security.Batch (Public Pair)
open IdealSecret (Bits)
variable {A : Type} {enc : A ↪ Word}
variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Private.Window
open Lottery.AddressSampler (rank)
variable {L w : Nat → Nat} {σ : Nat → Type}
    {H : Book m q L w} {p : Inputs S W m q r}
    {B : Nat → Phase.Private.Original P bits m σ r}
    {U : Nat → Phase.Private.Tagged P bits m q σ r} {c : Bool}

open Pack.Keyed (Policy)
open Pack (Input partialMask)
abbrev MaskCode := Word × Word
def maskEncoding := encProd encBits encBits
def requestEncoding := encProd cellEncoding encUnary

structure Checks where
  first : CellInput × Nat → Bool
  row : (CellInput × Nat) × MaskCode → Bool
  accept : CellInput × MaskCode → Bool

structure Checks.Time (g : Checks) : Prop where
  first : ComputableInPolyTime g.first requestEncoding encBool
  row : ComputableInPolyTime g.row (encProd requestEncoding maskEncoding) encBool
  accept : ComputableInPolyTime g.accept (encProd cellEncoding maskEncoding) encBool

namespace Checks

variable (g : Checks)

def blanks (m q : Nat → Nat) (x : CellInput) : MaskCode :=
  let z := x.1.1.1.1
  (bitTab (m z + 1) fun _ ↦ false, bitTab (q z + 1) fun _ ↦ false)

def update (m q : Nat → Nat) (x : CellInput) (a : MaskCode) : MaskCode :=
  let z := x.1.1.1.1
  (bitTab (m z + 1) fun u ↦ g.first (x,u),
    bitTab (q z + 1) fun s ↦ g.row ((x,s),cutBits s a))

def walk (m q : Nat → Nat) (x : CellInput) (d : Nat) : MaskCode :=
  (g.update m q x)^[d] (blanks m q x)

def guess (m q : Nat → Nat) (x : CellInput) : MaskCode :=
  let z := x.1.1.1.1
  g.walk m q x (m z+1+(q z+1))

variable {g}

theorem sizeInput : ComputableInPolyTime (fun x : CellInput ↦ x.1.1.1.1) cellEncoding encUnary := by
  let card := encProd (encProd encUnary encUnary) encBits
  let control := encProd (encProd encUnary encUnary) encBool
  exact (ComputableInPolyTime.fst (encProd card control) encBits).fst'.fst'.fst'

theorem blanks_time (s : Sizes S m q r) :
    ComputableInPolyTime (blanks m q) cellEncoding maskEncoding := by
  have members := unary_add' (s.members.comp sizeInput) (.const 1)
  have queries := unary_add' (s.queries.comp sizeInput) (.const 1)
  exact (bitTab_time (f := fun _ _ ↦ false) members (.const false)).prod
    (bitTab_time (f := fun _ _ ↦ false) queries (.const false))

theorem Time.update (ht : g.Time) (s : Sizes S m q r) :
    ComputableInPolyTime (fun x : CellInput × MaskCode ↦ g.update m q x.1 x.2)
      (encProd cellEncoding maskEncoding) maskEncoding := by
  let par := encProd cellEncoding maskEncoding
  have root := ComputableInPolyTime.fst cellEncoding maskEncoding
  have x := ComputableInPolyTime.fst par encUnary
  have code := root.comp x
  have a := (ComputableInPolyTime.snd cellEncoding maskEncoding).comp x
  have id := ComputableInPolyTime.snd par encUnary
  have msg := code.prod id
  have z := sizeInput.comp root
  have cut := cutBits_time.comp (id.prod a)
  exact (bitTab_time (f := fun x u ↦ g.first (x.1,u)) (unary_add' (s.members.comp z) (.const 1))
    (ht.first.comp msg)).prod
    (bitTab_time (f := fun x i ↦ g.row ((x.1,i),cutBits i x.2))
      (unary_add' (s.queries.comp z) (.const 1)) (ht.row.comp (msg.prod cut)))

theorem walk_size (g : Checks) (m q : Nat → Nat) (x : CellInput) (d : Nat) :
    (maskEncoding (g.walk m q x d)).length =
      (maskEncoding (blanks m q x)).length := by
  cases d with
  | zero => rfl
  | succ d =>
    rw [walk, Function.iterate_succ_apply']
    simp only [maskEncoding, length_encProd, encBits_apply, blanks, update, bitTab,
      List.length_map, List.length_range]

theorem Time.guess (ht : g.Time) (s : Sizes S m q r) :
    ComputableInPolyTime (g.guess m q) cellEncoding maskEncoding := by
  have n := unary_add' (unary_add' (s.members.comp sizeInput) (.const 1))
    (unary_add' (s.queries.comp sizeInput) (.const 1))
  exact iterateWith (step := g.update m q) id' n (blanks_time s) (ht.update s)
    (blanks_time s).polyBounded_length (fun x d _ ↦ le_of_eq (walk_size g m q x d))

end Checks

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
