module

public import Proofs.BeeKEM.PPT.Frontier.Input

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)

def allBelow (n : Nat) (f : Nat → Bool) : Bool := (List.range n).all f

theorem allBelow_iff {n : Nat} {f : Nat → Bool} :
    allBelow n f = true ↔ ∀ i : Fin n, f i.val = true := by
  simp only [allBelow, List.all_eq_true, List.mem_range]
  exact ⟨fun h i ↦ h i.val i.isLt, fun h i hi ↦ h ⟨i, hi⟩⟩

@[fun_prop] theorem allBelow_time {A : Type} {enc : A ↪ Word}
    {n : A → Nat} {f : A → Nat → Bool}
    (hn : ComputableInPolyTime n enc encUnary)
    (hf : ComputableInPolyTime (fun a : A × Nat ↦ f a.1 a.2) (encProd enc encUnary) encBool) :
    ComputableInPolyTime (fun a ↦ allBelow (n a) (f a)) enc encBool :=
  allWith hf id' (unary_range' hn)

def agreesPair (x y : Word) : Bool :=
  if left x = left y then decide (right x = right y) else true

def agreesTable (labels : Word) : Bool :=
  allBelow (len labels) fun i ↦
    allBelow (len labels) fun j ↦ agreesPair (get labels i) (get labels j)

def agreesCode (v : Word) : Bool :=
  agreesTable (left (left (left (left (left (right v))))))

theorem agreesTable_time : ComputableInPolyTime agreesTable encBits encBool := by
  unfold agreesTable
  refine allBelow_time (len_time id') ?_
  refine allBelow_time (len_time (ComputableInPolyTime.fst encBits encUnary)) ?_
  have base := ComputableInPolyTime.fst (encProd encBits encUnary) encUnary
  have j := ComputableInPolyTime.snd (encProd encBits encUnary) encUnary
  have x := get_time base.fst' base.snd'
  have y := get_time base.fst' j
  exact ((left_time x).decide_eq' (left_time y)).ite_decide
    ((right_time x).decide_eq' (right_time y)) (.const true)

theorem agreesCode_time : ComputableInPolyTime agreesCode encBits encBool :=
  agreesTable_time.comp
    (left_time (left_time (left_time (left_time (left_time (right_time id'))))))

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

private theorem agreesPair_iff (S : Setup P bits) (W : Wire P) (z : Nat)
    (x y : Batch.Pair (P z)) :
    agreesPair (pairCode S W z x) (pairCode S W z y) = true ↔ (x.1 = y.1 → x.2 = y.2) := by
  rw [agreesPair, pairCode, pairCode, left_pair, left_pair]
  by_cases eq : x.1 = y.1
  · rw [ite_eq_left (congrArg (W.pk z) eq), decide_eq_true_eq, right_pair, right_pair]
    simp [message, eq]
  · simp [eq]

theorem agreesTable_value (S : Setup P bits) (W : Wire P) (z : Nat)
    {u l h : Nat} (x : Draw (P z) u l h) :
    agreesTable (arr fun i : Wide.Index u l h ↦
      pairCode S W z (x.1 ((Wide.code u l h).symm i))) = Pack.agrees (S.e z) x := by
  rw [Bool.eq_iff_iff, Pack.agrees_iff]
  simp only [agreesTable, len_arr, allBelow_iff, get_arr, agreesPair_iff, Pack.Agrees]
  exact (Wide.code u l h).symm.forall_congr fun _ ↦
    (Wide.code u l h).symm.forall_congr fun _ ↦ Iff.rfl

private theorem agrees_reserve (p : Inputs S W m q r) (z : Nat)
    (t : Plain.Tapes P bits m q (Varying.height q) z) (a b : Word) :
    agreesCode (pair a (pair (p.reserve.code z t) b)) = Pack.agrees (S.e z) t.1.1.1 := by
  have fst (v w : Word) : left (frame (v,w)) = v := left_pair v w
  simp only [agreesCode, right_pair, left_pair, Inputs.reserve, Inputs.protocol, Source.both, fst]
  exact agreesTable_value S W z t.1.1.1

theorem agreesCode_raw (p : Inputs S W m q r) (z : Nat)
    (ps : Fin (sizes m q (Varying.height q) z) → (P z).PK)
    (t : Plain.Tapes P bits m q (Varying.height q) z)
    (vs : Fin (Varying.height q z) → Version (P z))
    (us : Fin (Varying.height q z) → Bits (bits z)) :
    agreesCode (rawViewCode W z ps (p.reserve.code z t) vs us) = Pack.agrees (S.e z) t.1.1.1 :=
  agrees_reserve p z t _ _

theorem agreesCode_flex (p : Inputs S W m q r) (z : Nat)
    (ps : Fin (sizes m q (Varying.height q) z) → (P z).PK)
    (t : Plain.Tapes P bits m q (Varying.height q) z) (aux : (P z).PK)
    (vs : Fin (Varying.height q z) → Version (P z))
    (keys : Fin (Varying.height q z) → (P z).DK) :
    agreesCode (flexViewCode S W z ps (p.reserve.code z t) aux vs keys) =
      Pack.agrees (S.e z) t.1.1.1 :=
  agrees_reserve p z t _ _

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
