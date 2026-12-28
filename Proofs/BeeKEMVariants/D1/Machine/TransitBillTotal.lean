module

public import Proofs.BeeKEMVariants.D1.Machine.TransitBillPrice

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Bill
open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {n l : ℕ} {rs : List Head.Link}

def partSum (f : Fin Q → ℕ) (n : ℕ) := (((List.finRange Q).take n).map f).sum

theorem partSum_succ (f : Fin Q → ℕ) (i : Fin Q) :
    partSum f (i.val+1) = partSum f i.val + f i := by
  rw [partSum,partSum,List.take_succ_eq_append_getElem (by simp),
    List.map_append,List.sum_append,List.getElem_finRange]
  simp

def actualBits (tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A))
    (n : ℕ) := partSum (fun i ↦ (raw tr i).length) n

theorem submitted (h : Routing.Aligned I g a x y v X tr p)
    (le : n ≤ q z+1) (cover : n ≤ l) :
    Meta.submittedBits I tr X (padded id (p z)) n (g.group z)
      (mainTags g (p z) (List.ofFn x) W tr l) (auxTags g (List.ofFn x) tr l) = actualBits tr n := by
  let f := primary I tr X (p z) (g.group z) (mainTags g (p z) (List.ofFn x) W tr l)
  let b := fun n ↦ extra tr n (g.group z) (auxTags g (List.ofFn x) tr l)
  unfold Meta.submittedBits
  erw [flatten (tr:=tr) (n:=n)]
  change partSum f n + b n = actualBits tr n
  induction n with
  | zero =>
    have base : b 0 = 0 := Finset.sum_eq_zero fun d _ ↦ rfl
    rw [base,Nat.add_zero]
    rfl
  | succ n ih =>
    let i : Fin (q z+1) := ⟨n,le⟩
    have step : f i + b (n+1) = (raw tr i).length + b n := delta h (i:=i) cover
    have prev := ih (Nat.le_of_succ_le le) (Nat.le_of_succ_le cover)
    have real : actualBits tr (n+1) = actualBits tr n + (raw tr i).length :=
      partSum_succ (fun j ↦ (raw tr j).length) i
    rw [real,← prev,partSum_succ f i,Nat.add_assoc,step,Nat.add_comm _ (b n),Nat.add_assoc]

end Bill
end BeeKEMVariants.Dynamic.D1Transit
