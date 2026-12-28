module

public import Proofs.BeeKEM.PPT.Frontier.Unpack
public import Proofs.BeeKEM.PPT.Frontier.TaggedKey
public import Proofs.BeeKEM.PPT.Frontier.PublicTest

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
variable {H N : Nat} {X : Type} {Q : Nat → Nat}

theorem observe_raw_key {p : Inputs S W m q r} {D : RawPlans P bits m q Q} {f : Observer}
    (b : Boxes p) (pos : ComputableInPolyTime Q encUnary encNat)
    (shape : RawShape S D) (time : Time f) (read : RawReads p D f)
    (V : Compile.Original.Devices D) :
    KeyBatch p p.original (n := sizes m q (Varying.height q))
      (fun z k ↦ Raw.Machine.hk (V z k)) := by
  refine ⟨route Q (Varying.height q) (keyData p b) f,
    route_time pos p.size.height (keyData_time p b) time, ?_⟩
  intro z k a s y coins keys
  change route Q (Varying.height q) (keyData p b) f (((z,k),extras p z coins keys),
      pair (address a) (pair (seeds p z (p.reserve.code z) s) (publicInput W z y))) =
    (Raw.Machine.hk (V z k) a s y coins keys).value
  cases hit : Flex.Machine.target (Q z) (Varying.height q z) a with
  | none => rw [route_no hit, Raw.Machine.hk, hit]
  | some t =>
    rw [route_yes hit, Raw.Machine.hk, hit]
    simp only [Raw.Machine.hkr_value]
    rw [keyData_value p b z (p.reserve.code z) (D z k t.index t.branch)
      (shape z k t.index t.branch) t.layer s y coins keys]
    exact congrArg (Flex.Machine.answer t.branch) (read z k t.index t.branch _ _ _ _)

theorem observe_raw_cipher {p : Inputs S W m q r} {D : RawPlans P bits m q Q} {f : Observer}
    (b : Boxes p) (pos : ComputableInPolyTime Q encUnary encNat)
    (shape : RawShape S D) (time : Time f) (read : RawReads p D f)
    (V : Compile.Original.Devices D) :
    CipherBatch S W p.original (n := sizes m q (Varying.height q))
      (fun z k ↦ Raw.Machine.se (V z k)) := by
  refine ⟨choose S Q (Varying.height q) (pairData S),
    route Q (Varying.height q) (rawData p b) f,
    choose_time pos p (pairData_time p), route_time pos p.size.height (rawData_time p b) time,
    ?_, ?_⟩
  · intro z k a s y
    change choose S Q (Varying.height q) (pairData S)
      ((z,k), pair (address a) (pair (seeds p z (p.reserve.code z) s) (publicInput W z y))) =
      queryPair S z (Raw.Machine.se (V z k) a s y)
    cases hit : Flex.Machine.target (Q z) (Varying.height q z) a with
    | none => rw [choose_no hit, Raw.Machine.se, hit]; rfl
    | some t =>
      rw [choose_yes hit, Raw.Machine.se, hit]
      simp only [queryPair, Raw.Machine.messages_value]
      unfold seeds
      rw [pairData_value p z (p.reserve.code z) s.1 _ _ t.layer y.peer _
        (shape z k t.index t.branch).1]
      rfl
  · intro z k a s y ct
    change route Q (Varying.height q) (rawData p b) f (((z,k),cipherCode W z ct),
        pair (address a) (pair (seeds p z (p.reserve.code z) s) (publicInput W z y))) =
      queryBit (Raw.Machine.se (V z k) a s y) ct
    cases hit : Flex.Machine.target (Q z) (Varying.height q z) a with
    | none => rw [route_no hit, Raw.Machine.se, hit]; rfl
    | some t =>
      rw [route_yes hit, Raw.Machine.se, hit]
      simp only [queryBit, Raw.Machine.cpa_value]
      rw [rawData_value p b z (p.reserve.code z) (D z k t.index t.branch)
        (shape z k t.index t.branch) t.layer s y ct]
      exact congrArg (Flex.Machine.answer t.branch) (read z k t.index t.branch _ _ _ _)

theorem observe_flex_cipher {p : Inputs S W m q r} {D : FlexPlans P bits m q Q} {f : Observer}
    (b : Boxes p) (pos : ComputableInPolyTime Q encUnary encNat)
    (shape : FlexShape S D) (time : Time f) (read : FlexReads p D f)
    (V : Flex.Machine.Devices D) :
    CipherBatch S W p.tagged (n := sizes m q (Varying.height q))
      (fun z k ↦ Flex.Machine.se (V z k)) := by
  refine ⟨choose S Q (Varying.height q) (pairData S),
    route Q (Varying.height q) (taggedData p b) f,
    choose_time pos p (pairData_time p), route_time pos p.size.height (taggedData_time p b) time,
    ?_, ?_⟩
  · intro z k a s y
    change choose S Q (Varying.height q) (pairData S)
      ((z,k), pair (address a) (pair (tags p z (p.reserve.code z) s) (publicInput W z y))) =
      queryPair S z (Flex.Machine.se (V z k) a s y)
    cases hit : Flex.Machine.target (Q z) (Varying.height q z) a with
    | none => rw [choose_no hit, Flex.Machine.se, hit]; rfl
    | some t =>
      rw [choose_yes hit, Flex.Machine.se, hit]
      simp only [queryPair, Flex.Machine.messages_value]
      unfold tags
      rw [pairData_value p z (p.reserve.code z) s.1 _ _ t.layer y.peer _
        (shape z k t.index t.branch)]
      rfl
  · intro z k a s y ct
    change route Q (Varying.height q) (taggedData p b) f (((z,k),cipherCode W z ct),
        pair (address a) (pair (tags p z (p.reserve.code z) s) (publicInput W z y))) =
      queryBit (Flex.Machine.se (V z k) a s y) ct
    cases hit : Flex.Machine.target (Q z) (Varying.height q z) a with
    | none => rw [route_no hit, Flex.Machine.se, hit]; rfl
    | some t =>
      rw [route_yes hit, Flex.Machine.se, hit]
      simp only [queryBit, Flex.Machine.cpa_value]
      rw [taggedData_value p b z (p.reserve.code z) (D z k t.index t.branch)
        (shape z k t.index t.branch) t.layer s y ct]
      exact congrArg (Flex.Machine.answer t.branch) (read z k t.index t.branch _ _ _ _ _)

theorem rawWork {p : Inputs S W m q r} {D : RawPlans P bits m q Q} {f : Observer}
    (b : Boxes p) (pos : ComputableInPolyTime Q encUnary encNat)
    (shape : RawShape S D) (time : Time f) (read : RawReads p D f)
    (V : Compile.Original.Devices D) : RawWork p pos V := by
  have pack : RawBatch p pos V :=
    ⟨observe_raw_key b pos shape time read V, observe_raw_cipher b pos shape time read V,
      observe_root b pos shape time read V⟩
  exact pack.compile b

theorem flexWork {p : Inputs S W m q r} {D : FlexPlans P bits m q Q} {f : Observer}
    (b : Boxes p) (pos : ComputableInPolyTime Q encUnary encNat)
    (shape : FlexShape S D) (time : Time f) (read : FlexReads p D f)
    (V : Flex.Machine.Devices D) : FlexWork p pos V := by
  have pack : FlexBatch p V :=
    ⟨observe_flex_key b pos shape time read V, observe_flex_cipher b pos shape time read V⟩
  exact pack.compile b pos

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
