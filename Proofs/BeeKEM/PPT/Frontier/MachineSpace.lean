module

public import Proofs.BeeKEM.PPT.Frontier.TallyFinal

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

structure Program where
  driver : Driver
  fast : driver.Time
  coefficient : Nat
  degree : Nat

abbrev Cell := Option (Nat × Word)

def capacity (a : Program) (n : Nat) := a.coefficient * (n+1)^a.degree

def store (a : Program) (n : Nat) (w : Word) : Cell :=
  if w.length ≤ capacity a n then some (n,w) else none

def beginAt (a : Program) (w : Word) : Cell :=
  store a w.length (a.driver.boot w)

def next (a : Program) : Cell → Word → Cell
  | none, _ => none
  | some (n,st), y => store a (max n y.length) (a.driver.resume (st,y))

def memory (z : Nat) (s : Cell) : Word := pair (encUnary z) (modeState id s)

def space (a : Program) (n : Nat) := 4*n+6+capacity a n

theorem space_poly (a : Program) : PolynomiallyBounded (space a) := by
  unfold space capacity
  fun_prop

open TreeStack (size_pair size_unary)

theorem store_size (a : Program) (w : Word) (hz : z ≤ n) (hi : i ≤ n) :
    (memory z (store a i w)).length ≤ space a n := by
  have le : capacity a i ≤ capacity a n :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ hi) _)
  unfold store
  split <;> simp only [memory,modeState,maybeCode,present,absent,id_eq,size_pair,size_unary,
    List.length_cons,List.length_nil,space] <;> omega

theorem capacity_time (a : Program) : ComputableInPolyTime (capacity a) encUnary encUnary :=
  unary_mul' (.const _) ((unary_pow a.degree).comp (unary_add' id' (.const 1)))

theorem store_time (a : Program) {n : A → Nat} {w : A → Word}
    (hn : ComputableInPolyTime n enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ modeState id (store a (n x) (w x))) enc encBits := by
  have ok := unary_le' (length_bits.comp hw) ((capacity_time a).comp hn)
  have u : ComputableInPolyTime encUnary encUnary encBits := of_eq fun _ ↦ rfl
  have time := ok.ite_decide (present_time (pair_time (u.comp hn) hw)) (.const absent)
  convert time using 1
  funext x
  simp only [store,Function.comp_apply]
  split <;> rfl

end Machine

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
