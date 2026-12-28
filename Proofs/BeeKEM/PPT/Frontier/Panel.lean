module

public import Proofs.BeeKEM.PPT.Frontier.Route
public import Proofs.BeeKEM.PPT.Frontier.Parent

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
open Flex.Machine (Address)
variable {H N : Nat} {X : Type}

def store (p : Inputs S W m q r) (z : Nat) (write : X → Word)
    (s : Batch.Pool.Private (P z) X (bits z) H N) : Word :=
  pair (pair (pair (pair (W.pk z s.1.1.1.1) (pairCode S W z s.1.1.1.2))
    (List.ofFn s.1.1.2)) (write s.1.2)) (layersCode p z s.2)

def seeds (p : Inputs S W m q r) (z : Nat) (write : X → Word)
    (s : Raw.Private (P z) X (bits z) H N) : Word :=
  pair (store p z write s.1) (arr fun j ↦ List.ofFn (s.2 j))

def tags (p : Inputs S W m q r) (z : Nat) (write : X → Word)
    (s : Flex.Private (P z) X (bits z) H N) : Word :=
  pair (store p z write s.1) (arr fun j ↦ List.ofFn (S.enc z (s.2 j)))

def exposed (p : Inputs S W m q r) (z : Nat) (write : X → Word)
    (s : Raw.Side (P z) X (bits z) H N) : Word :=
  pair (pair (pair (store p z write s.1.1.1) (publicCode W z s.1.1.2))
    (arr fun j ↦ List.ofFn (s.1.2 j))) (extraCode p z s.2)

def rawViewCode (W : Wire P) (z : Nat) {n : Nat} (ps : Fin N → (P z).PK)
    (t : Word) (vs : Fin H → Version (P z)) (us : Fin H → Bits n) :=
  pair (publicCode W z ps) (pair t (pair (pathCode W z vs) (arr fun j ↦ List.ofFn (us j))))

def flexViewCode (S : Setup P bits) (W : Wire P) (z : Nat) (ps : Fin N → (P z).PK)
    (t : Word) (aux : (P z).PK) (vs : Fin H → Version (P z)) (keys : Fin H → (P z).DK) :=
  pair (publicCode W z ps) (pair t (pair (W.pk z aux)
    (pair (pathCode W z vs) (arr fun j ↦ List.ofFn (S.enc z (keys j))))))

def origin (w : Word) := left (left (left w))
def top (w : Word) := right (origin w)
def context (w : Word) := right (left w)
def up (w : Word) (i : Nat) := parentPair (top w) (right w) i

theorem origin_store (p : Inputs S W m q r) (z : Nat) (write : X → Word)
    (s : Batch.Pool.Private (P z) X (bits z) H N) :
    origin (store p z write s) = pair (W.pk z s.1.1.1.1) (pairCode S W z s.1.1.1.2) := by
  simp only [origin,store,left_pair]

theorem context_store (p : Inputs S W m q r) (z : Nat) (write : X → Word)
    (s : Batch.Pool.Private (P z) X (bits z) H N) :
    context (store p z write s) = write s.1.2 := by
  simp only [context,store,left_pair,right_pair]

theorem rows_store (p : Inputs S W m q r) (z : Nat) (write : X → Word)
    (s : Batch.Pool.Private (P z) X (bits z) H N) :
    right (store p z write s) = layersCode p z s.2 := right_pair _ _

theorem top_store (p : Inputs S W m q r) (z : Nat) (write : X → Word)
    (s : Batch.Pool.Private (P z) X (bits z) H N) :
    top (store p z write s) = pairCode S W z s.1.1.1.2 := by
  rw [top, origin_store, right_pair]

theorem up_store (p : Inputs S W m q r) (z : Nat) (write : X → Word)
    (s : Batch.Pool.Private (P z) X (bits z) H N) (i : Fin H)
    (ps : Fin N → (P z).PK) (fill : (P z).SK) :
    up (store p z write s) i.val =
      pairCode S W z (Batch.Path.parent s.1.1.1.2 (Batch.Pool.place fill ps s.2) i) := by
  rw [up,top_store,rows_store,parentPair_value p z _ _ ps fill]

theorem up_time {w : A → Word} {i : A → Nat} (hw : ComputableInPolyTime w enc encBits)
    (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ up (w a) (i a)) enc encBits :=
  parentPair_time (right_time (left_time (left_time (left_time hw)))) (right_time hw) hi

variable {Q : Nat → Nat}
abbrev RawPlans (P : Nat → Suite) (bits m q Q : Nat → Nat) :=
  Direct.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
    (sizes m q (Varying.height q)) Q

abbrev FlexPlans (P : Nat → Suite) (bits m q Q : Nat → Nat) :=
  Flex.Plans P (Plain.Tapes P bits m q (Varying.height q)) bits (Varying.height q)
    (sizes m q (Varying.height q)) Q

def RawReads (p : Inputs S W m q r) (D : RawPlans P bits m q Q) (f : Observer) : Prop :=
  ∀ z k (i : Fin (Q z)) b ps t vs us,
    f (((z,k),i.val,b),rawViewCode W z ps (p.reserve.code z t) vs us) =
      (D z k i b).observe ps t vs us

def FlexReads (p : Inputs S W m q r) (D : FlexPlans P bits m q Q) (f : Observer) : Prop :=
  ∀ z k (i : Fin (Q z)) b ps t aux vs keys,
    f (((z,k),i.val,b),flexViewCode S W z ps (p.reserve.code z t) aux vs keys) =
      (D z k i b).observe ps t aux vs keys

def RawShape (S : Setup P bits) (D : RawPlans P bits m q Q) : Prop :=
  ∀ z k i b, (D z k i b).fill = S.fill z ∧ (D z k i b).encode = S.e z

def FlexShape (S : Setup P bits) (D : FlexPlans P bits m q Q) : Prop :=
  ∀ z k i b, (D z k i b).fill = S.fill z

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
