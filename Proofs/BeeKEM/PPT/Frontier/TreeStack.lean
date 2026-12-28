module

public import Proofs.BeeKEM.PPT.Frontier.Packet
public import Proofs.BeeKEM.PPT.Frontier.Engine

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

def blank : Word := pair (encUnary 0) []

def tomb (u : Nat) : Word := pair (encUnary 1) (encUnary u)

def leaf (u : Nat) (pk : Word) : Word := pair (encUnary 2) (pair (encUnary u) pk)

def branch (vs : Word) : Word := pair (encUnary 3) vs

def one (a : Word) : Word := encList encBits [a]

def join (l r vs : Word) : Word := l ++ r ++ one (branch vs)

def versions (W : Wire P) (z : Nat) (vs : List (Version (P z))) : Word :=
  encList encBits (vs.map (versionCode W z))

def keys (W : Wire P) (z : Nat) (ps : List (P z).PK) : Word :=
  encList encBits (ps.map (W.pk z))

def nodes (W : Wire P) (z : Nat) : Tree (User M) (P z) → List Word
  | .empty => [blank]
  | .tomb u => [tomb u.val]
  | .leaf u p => [leaf u.val (W.pk z p)]
  | .node l r vs => nodes W z l ++ nodes W z r ++ [branch (versions W z vs)]

theorem size_pair (x y : Word) : (pair x y).length = 2*x.length + 1 + y.length := by
  simp only [pair, frame, length_encProd, encBits_apply]

theorem size_one (x : Word) : (one x).length = 2*x.length + 1 := by
  simp only [one, encList_cons, encList_nil, encBits_apply, List.append_nil, length_delimit]

theorem size_unary (n : Nat) : (encUnary n).length = n := by
  rw [encUnary_apply, List.length_replicate]

theorem size_join (l r vs : Word) :
    (join l r vs).length = l.length + r.length + (2 * vs.length + 15) := by
  rw [join, List.length_append, List.length_append, size_one, branch, size_pair, size_unary]
  omega

theorem bits_list (xs : List Word) : list (encList encBits xs) = xs :=
  (Decoder.list Decoder.bits).decode_enc _

theorem unary_time {f : A → Nat} (hf : ComputableInPolyTime f enc encUnary) :
    ComputableInPolyTime (fun a ↦ encUnary (f a)) enc encBits := hf.of_enc_eq fun _ ↦ rfl

theorem one_time {f : A → Word} (hf : ComputableInPolyTime f enc encBits) :
    ComputableInPolyTime (fun a ↦ one (f a)) enc encBits :=
  ((ComputableInPolyTime.cons encBits).comp (hf.prod (.const []))).of_enc_eq fun _ ↦ rfl

theorem leaf_time {u : A → Nat} {pk : A → Word} (hu : ComputableInPolyTime u enc encUnary)
    (hp : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a ↦ leaf (u a) (pk a)) enc encBits :=
  pair_time (.const _) (pair_time (unary_time hu) hp)

theorem join_time {l r vs : A → Word} (hl : ComputableInPolyTime l enc encBits)
    (hr : ComputableInPolyTime r enc encBits) (hv : ComputableInPolyTime vs enc encBits) :
    ComputableInPolyTime (fun a ↦ join (l a) (r a) (vs a)) enc encBits :=
  bitsAppend (bitsAppend hl hr) (one_time (pair_time (.const _) hv))

end TreeStack

open TreeStack

def treeCode (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) : Word :=
  encList encBits (nodes W z t)

namespace TreeStack

variable {W : Wire P} {z : Nat}

theorem code_node (W : Wire P) (z : Nat) (l r : Tree (User M) (P z))
    (vs : List (Version (P z))) :
    treeCode W z (.node l r vs) =
      join (treeCode W z l) (treeCode W z r) (versions W z vs) := by
  simp only [treeCode, nodes, encList_append, join, one]

theorem code_node_length (W : Wire P) (z : Nat) (l r : Tree (User M) (P z))
    (vs : List (Version (P z))) :
    (treeCode W z (.node l r vs)).length =
      (treeCode W z l).length + (treeCode W z r).length + (2*(versions W z vs).length+15) := by
  rw [code_node, size_join]

theorem code_empty_length (W : Wire P) (z : Nat) (M : Nat) :
    (treeCode W z (.empty : Tree (User M) _)).length = 3 := rfl

theorem code_tomb_length (W : Wire P) (z : Nat) (u : User M) :
    (treeCode W z (.tomb u)).length = 2*u.val + 7 := by
  change (one (tomb u.val)).length = _
  rw [size_one, tomb, size_pair, size_unary, size_unary]
  omega

theorem code_leaf_length (W : Wire P) (z : Nat) (u : User M) (p : (P z).PK) :
    (treeCode W z (.leaf u p)).length = 4*u.val + 2*(W.pk z p).length + 13 := by
  change (one (leaf u.val (W.pk z p))).length = _
  rw [size_one, leaf, size_pair, size_pair, size_unary, size_unary]
  omega

theorem size_pos (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) :
    0 < (treeCode W z t).length := by
  cases t <;> simp only [code_empty_length, code_tomb_length, code_leaf_length,
    code_node_length] <;> omega

abbrev Op := Word → Word → Word → Word

def step (f : Op) (cap : Nat) (s : List Word) (v : Word) : List Word :=
  if left v = encUnary 3 then
    let l := s.getD 1 []
    let r := s.getD 0 []
    let raw := join (left l) (left r) (right v)
    (pair raw (f v l r)).take cap :: s.drop 2
  else
    (pair (one v) (f v [] [])).take cap :: s

def scan (f : Op) (bound : Nat) (t : Word) : Word :=
  let cap := 2 * t.length + 1 + bound
  right (((list t).foldl (step f cap) []).headD [])

theorem step_size (f : Op) (cap : Nat) (s : List Word) (v : Word) :
    (encList encBits (step f cap s v)).length ≤
      (encList encBits s).length + (2 * cap + 1) := by
  have drop := SizedListEncoding.length_drop_le encBits (encL := encList encBits) s 2
  unfold step
  split <;> simp only [encList_cons, List.length_append, length_delimit, encBits_apply,
    List.length_take] <;> omega

theorem scan_time {f : A → Op} {bound : A → Nat} {t : A → Word}
    (hb : ComputableInPolyTime bound enc encUnary)
    (ht : ComputableInPolyTime t enc encBits)
    (hf : ∀ {B : Type} {i : B ↪ Word} {a : B → A} {v l r : B → Word},
      ComputableInPolyTime a i enc → ComputableInPolyTime v i encBits →
      ComputableInPolyTime l i encBits → ComputableInPolyTime r i encBits →
      ComputableInPolyTime (fun b ↦ f (a b) (v b) (l b) (r b)) i encBits) :
    ComputableInPolyTime (fun x ↦ scan (f x) (bound x) (t x)) enc encBits := by
  let cap := fun x ↦ 2 * (t x).length + 1 + bound x
  have hc : ComputableInPolyTime cap enc encUnary :=
    unary_add' (unary_add' (unary_mul' (.const 2) (length_bits_comp ht)) (.const 1)) hb
  have input := (Decoder.list Decoder.bits).computableInPolyTime.comp ht
  have log := ComputableInPolyTime.fst (encProd enc (encList encBits)) encBits
  have v := ComputableInPolyTime.snd (encProd enc (encList encBits)) encBits
  have par := log.fst'
  have s := log.snd'
  have l := listGetDWithInput s (.const 1) []
  have r := listGetDWithInput s (.const 0) []
  have raw := join_time (left_time l) (left_time r) (right_time v)
  have hc' := hc.comp par
  have node := (ComputableInPolyTime.cons encBits).comp
    ((take_time (pair_time raw (hf par v l r)) hc').prod (listDropWithInput s (.const 2)))
  have tip := (ComputableInPolyTime.cons encBits).comp
    ((take_time (pair_time (one_time v) (hf par v (.const []) (.const []))) hc').prod s)
  have st := ((left_time v).decide_eq' (.const (encUnary 3))).ite_decide node tip
  have stack := foldlWith_of_bounded_growth
    (step := fun a ↦ step (f a) (cap a)) id' input (.const []) st
    (growth := fun x ↦ 2 * cap x + 1)
    (((PolyBounded.const 2).mul hc.polyBounded).add (.const 1))
    (fun x s v _ ↦ step_size (f x) (cap x) s v)
  exact right_time (listHeadDWithInput stack (.const []))
def packed (W : Wire P) (z : Nat) (F : Tree (User M) (P z) → Word)
    (t : Tree (User M) (P z)) := pair (treeCode W z t) (F t)

structure Law (W : Wire P) (z : Nat) (f : Op) (F : Tree (User M) (P z) → Word)
    (C : Tree (User M) (P z) → Prop) : Prop where
  sub : ∀ l r vs, C (.node l r vs) → C l ∧ C r
  empty : f blank [] [] = F .empty
  tomb : ∀ u, f (TreeStack.tomb u.val) [] [] = F (.tomb u)
  leaf : ∀ u p, f (TreeStack.leaf u.val (W.pk z p)) [] [] = F (.leaf u p)
  node : ∀ l r vs, C (.node l r vs) →
    f (branch (versions W z vs)) (packed W z F l) (packed W z F r) = F (.node l r vs)

variable {f : Op} {F : Tree (User M) (P z) → Word} {C : Tree (User M) (P z) → Prop}

theorem Law.run (law : Law W z f F C) (t : Tree (User M) (P z)) (ht : C t)
    (B cap : Nat) (fit : ∀ u, C u → (treeCode W z u).length ≤ (treeCode W z t).length →
      (F u).length ≤ B) (limit : 2 * (treeCode W z t).length + 1 + B ≤ cap)
    (s : List Word) :
    (nodes W z t).foldl (step f cap) s = packed W z F t :: s := by
  induction t generalizing s with
  | empty =>
    change (pair (treeCode W z (.empty : Tree (User M) _)) (f blank [] [])).take cap :: s = _
    rw [law.empty, List.take_of_length_le (by rw [size_pair]; exact
      (Nat.add_le_add_left (fit _ ht le_rfl) _).trans limit)]
    rfl
  | tomb u =>
    change (pair (treeCode W z (.tomb u)) (f (TreeStack.tomb u.val) [] [])).take cap :: s = _
    rw [law.tomb, List.take_of_length_le (by rw [size_pair]; exact
      (Nat.add_le_add_left (fit _ ht le_rfl) _).trans limit)]
    rfl
  | leaf u p =>
    change (pair (treeCode W z (.leaf u p)) (f (TreeStack.leaf u.val (W.pk z p)) [] [])).take cap :: s = _
    rw [law.leaf, List.take_of_length_le (by rw [size_pair]; exact
      (Nat.add_le_add_left (fit _ ht le_rfl) _).trans limit)]
    rfl
  | node l r vs il ir =>
    obtain ⟨hl,hr⟩ := law.sub l r vs ht
    have lsmall : (treeCode W z l).length ≤ (treeCode W z (.node l r vs)).length := by
      rw [code_node_length]
      omega
    have rsmall : (treeCode W z r).length ≤ (treeCode W z (.node l r vs)).length := by
      rw [code_node_length]
      omega
    have le : (pair (treeCode W z (.node l r vs)) (F (.node l r vs))).length ≤ cap := by
      rw [size_pair]
      exact (Nat.add_le_add_left (fit _ ht le_rfl) _).trans limit
    rw [nodes, List.foldl_append, List.foldl_append,
      il hl (fun u hu h ↦ fit u hu (h.trans lsmall)) (by omega),
      ir hr (fun u hu h ↦ fit u hu (h.trans rsmall)) (by omega)]
    change (pair (join (left (packed W z F l)) (left (packed W z F r)) (versions W z vs))
      (f (branch (versions W z vs)) (packed W z F l) (packed W z F r))).take cap :: s = _
    rw [law.node l r vs ht, packed, packed, left_pair, left_pair, ← code_node,
      List.take_of_length_le le]
    rfl

theorem Law.value (law : Law W z f F C) (t : Tree (User M) (P z)) (ht : C t)
    (B : Nat) (fit : ∀ u, C u → (treeCode W z u).length ≤ (treeCode W z t).length →
      (F u).length ≤ B) :
    scan f B (treeCode W z t) = F t := by
  have decoded : list (treeCode W z t) = nodes W z t := bits_list _
  simp only [scan, decoded, law.run t ht B _ fit le_rfl]
  exact right_pair _ _

theorem Law.linear (law : Law W z f F C) (t : Tree (User M) (P z)) (ht : C t)
    (k : Nat) (fit : ∀ u, C u → (F u).length ≤ k * (treeCode W z u).length) :
    scan f (k * (treeCode W z t).length) (treeCode W z t) = F t :=
  law.value t ht _ fun u hu h ↦ (fit u hu).trans (Nat.mul_le_mul_left _ h)

end TreeStack

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
