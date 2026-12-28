module

public import Proofs.BeeKEMVariants.D1.Leaves
public import Proofs.BeeKEMVariants.Common.Couple
public import Proofs.BeeKEMVariants.Common.UniformEntry
public import Proofs.BeeKEM.PPT.Scalar.Keys
public import Proofs.BeeKEM.PPT.Frontier.Layout

@[expose] public section

namespace BeeKEMVariants.Dynamic.Open

open Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Heap
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
  {C : Local} {z k n v : ℕ} {α : Type}

abbrev Box := Word × Word

def pair (C : Local) (z : ℕ) (t : Bits k) : Word × Word :=
  C.pair (z, List.ofFn t)

def makeBox (C : Local) (z : ℕ) (f : Word × Word) (pk m : Word) : Box :=
  (f.1, m.zipWith Bool.xor (C.share (z, pk, f.2)))

def openBox (C : Local) (z : ℕ) (sk : Word) (b : Box) : Word :=
  (C.share (z, b.1, sk)).zipWith Bool.xor b.2

theorem pair_eq (hp : PairCorrect S W C) (t : Seed S z) :
    pair C z t = (W.pk z (generate S z t).1, message S z (generate S z t).2) :=
  hp z t

theorem agree (x y : Seed S z) :
    (P z).share (generate S z y).1 (generate S z x).2 =
      (P z).share (generate S z x).1 (generate S z y).2 := by
  have h (r : Seed S z) : (S.K z).sk (generate S z r).1 = (generate S z r).2 :=
    S.pointwise z r
  rw [← h x, ← h y, (S.K z).symmetry]

theorem makeBox_eq (hp : PairCorrect S W C) (hs : ShareCorrect S W C)
    (x y : Seed S z) (m : Bits (bits z)) :
    makeBox C z (pair C z x) (pair C z y).1 (List.ofFn m) =
      (W.pk z (generate S z x).1, List.ofFn
        (xor m (S.key z ((P z).share (generate S z y).1 (generate S z x).2)))) := by
  rw [pair_eq hp x, pair_eq hp y]
  simp only [makeBox, hs z, xor_word]
  rfl

theorem round_trip (hp : PairCorrect S W C) (hs : ShareCorrect S W C)
    (x y : Seed S z) (m : Bits (bits z)) :
    openBox C z (pair C z y).2 (makeBox C z (pair C z x) (pair C z y).1 (List.ofFn m)) =
      List.ofFn m := by
  rw [makeBox_eq hp hs, pair_eq hp y, agree x y]
  simp only [openBox, hs z, xor_word]
  let pad := S.key z ((P z).share (generate S z x).1 (generate S z y).2)
  change List.ofFn (xor pad (xor m pad)) = _
  rw [show xor m pad = xor pad m from ScalarTransfer.add_comm m pad, xor_cancel]

def follow (C : Local) (z : ℕ) (sk : Word) : List Box → Word × ℕ
  | [] => (sk, 0)
  | b :: rest =>
    let out := follow C z (openBox C z sk b) rest
    (out.1, out.2 + 1)

theorem follow_count (C : Local) (z : ℕ) (sk : Word) (bs : List Box) :
    (follow C z sk bs).2 = bs.length := by
  induction bs generalizing sk with
  | nil => rfl
  | cons b bs ih => simp only [follow, ih, List.length_cons]

structure Header where
  pk : Word
  boxes : Bool → Box

def issue (C : Local) (z : ℕ) (a : Bits k) (fresh : Bool → Bits k)
    (children : Bool → Word) : Header :=
  let key := pair C z a
  ⟨key.1, fun b ↦ makeBox C z (pair C z (fresh b)) (children b) key.2⟩

structure Tapes (α : Type) (k : ℕ) where
  key : α → Bits k
  fresh : α → Bool → Bits k
  last : Bits k

def name : Node α → α
  | .leaf a | .fork a _ _ => a

def child (l r : Node α) (b : Bool) : Node α := if b then r else l

def header (C : Local) (z : ℕ) (d : Tapes α k) : Node α → Header
  | .leaf a => ⟨(pair C z (d.key a)).1, fun _ ↦ ([], [])⟩
  | .fork a l r => issue C z (d.key a) (d.fresh a)
      (fun b ↦ (pair C z (d.key (name (child l r b)))).1)

theorem header_key (C : Local) (z : ℕ) (d : Tapes α k) (u : Node α) :
    (header C z d u).pk = (pair C z (d.key (name u))).1 := by
  cases u <;> rfl

structure Slice where
  node : ℕ → Header
  top : Box

def publish (C : Local) (z : ℕ) (d : Tapes α k) (t : Layout α) (J : Word) : Slice :=
  let h := fun i ↦ header C z d (t i)
  ⟨h, makeBox C z (pair C z d.last) (h 1).pk J⟩

def side (v : ℕ) : Bool := decide (v % 2 = 1)

def route (p : Slice) (v : ℕ) : List Box :=
  if _ : 2 ≤ v then (p.node (v / 2)).boxes (side v) :: route p (v / 2) else [p.top]
termination_by v
decreasing_by omega

def receive (C : Local) (z : ℕ) (p : Slice) (v : ℕ) (sk : Word) : Word × ℕ :=
  follow C z sk (route p v)

theorem route_length (p : Slice) (v : ℕ) : (route p v).length = Nat.log 2 v + 1 := by
  induction v using Nat.strong_induction_on with
  | ind v ih =>
    rw [route]
    split
    · rename_i h
      rw [List.length_cons, ih _ (by omega), Nat.log_of_one_lt_of_le (by decide) h]
    rw [Nat.log_of_lt (by omega)]
    rfl

theorem receive_count (C : Local) (z : ℕ) (p : Slice) (v : ℕ) (sk : Word) :
    (receive C z p v sk).2 = Nat.log 2 v + 1 := by
  rw [receive, follow_count, route_length]

theorem receive_bound (C : Local) (z : ℕ) (p : Slice) (hv : v ∈ leaves n) (sk : Word) :
    (receive C z p v sk).2 ≤ Nat.clog 2 n + 1 := by
  rw [receive_count, ← Heap.length]
  exact Nat.add_le_add_right (depth (leaf_iff.mp hv).2) 1

def encoded (C : Local) (z : ℕ) (d : Tapes α k) (u : Node α) : Word :=
  (pair C z (d.key (name u))).2

theorem child_at (t : Layout α) (v : ℕ) :
    child (t (2 * (v / 2))) (t (2 * (v / 2) + 1)) (side v) = t v := by
  unfold child side
  split <;> rename_i h <;> simp only [decide_eq_true_eq] at h <;> congr 1 <;> omega

inductive Passage (h : Node α → Header) (e : α) : Node α → List Box → List Box → Prop where
  | leaf (tail : List Box) : Passage h e (.leaf e) tail tail
  | fork {a : α} {l r : Node α} (b : Bool) {tail xs : List Box}
      (below : Passage h e (child l r b) ((h (.fork a l r)).boxes b :: tail) xs) :
      Passage h e (.fork a l r) tail xs

theorem passage_iff {e : α} (h : Node α → Header) (u : Node α) (tail : List Box) :
    u.dep e ↔ ∃ xs, Passage h e u tail xs := by
  constructor
  · intro hd
    induction u generalizing tail with
    | leaf a =>
      rw [Node.dep] at hd
      subst a
      exact ⟨tail, .leaf tail⟩
    | fork a l r il ir =>
      rw [Node.dep] at hd
      rcases hd with left | right
      · obtain ⟨xs, hx⟩ := il ((h (.fork a l r)).boxes false :: tail) left
        exact ⟨xs, .fork false hx⟩
      · obtain ⟨xs, hx⟩ := ir ((h (.fork a l r)).boxes true :: tail) right
        exact ⟨xs, .fork true hx⟩
  · rintro ⟨_, hx⟩
    induction hx with
    | leaf => exact rfl
    | fork b _ ih =>
      rw [Node.dep]
      cases b
      · exact .inl ih
      · exact .inr ih

theorem route_passage {t : Layout α} {e : α} (ok : Wired n t)
    (h : Node α → Header) (top : Box) (hv : v ∈ leaves n) (he : t v = .leaf e) :
    Passage h e (t 1) [top] (route ⟨h ∘ t, top⟩ v) := by
  let p : Slice := ⟨h ∘ t, top⟩
  let xs := route p v
  have go (i : ℕ) (lo : 0 < i) (hi : i < 2 * n)
      (sub : Passage h e (t i) (route p i) xs) : Passage h e (t 1) [top] xs := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases large : 2 ≤ i
      · have mem : i / 2 ∈ parents n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
        obtain ⟨a, eq⟩ := ok (i / 2) mem
        apply ih (i / 2) (by omega) (by omega) (by omega)
        rw [eq]
        apply Passage.fork (side i)
        rw [child_at, ← eq]
        rw [route, dite_eq_left large] at sub
        exact sub
      rw [show i = 1 by omega, route, dite_eq_right (by decide)] at sub
      exact sub
  obtain ⟨lo, hi⟩ := leaf_iff.mp hv
  exact go v (by omega) hi (he.symm ▸ Passage.leaf xs)

variable (hp : PairCorrect S W C) (hs : ShareCorrect S W C)
    (d : Tapes α (S.pairs z).length) (J : Bits (bits z)) {t : Layout α} {e : α}

include hp hs

theorem parent_step (a : α) (l r : Node α) (b : Bool) :
    openBox C z (encoded C z d (child l r b)) ((header C z d (.fork a l r)).boxes b) =
      encoded C z d (.fork a l r) := by
  let y := d.key (name (child l r b))
  change openBox C z (pair C z y).2
    (makeBox C z (pair C z (d.fresh a b)) (pair C z y).1 (pair C z (d.key a)).2) =
      (pair C z (d.key a)).2
  rw [pair_eq hp (d.key a)]
  exact round_trip hp hs (d.fresh a b) y (S.e z (generate S z (d.key a)).2)

theorem passage_value {u : Node α} {tail xs : List Box}
    (path : Passage (header C z d) e u tail xs) :
    (follow C z (encoded C z d (.leaf e)) xs).1 =
      (follow C z (encoded C z d u) tail).1 := by
  induction path with
  | leaf => rfl
  | fork b _ ih =>
    rw [ih, follow, parent_step hp hs d]

theorem reachable (u : Node α) (hd : u.dep e) :
    let last := makeBox C z (pair C z d.last) (header C z d u).pk (List.ofFn J)
    ∃ xs, Passage (header C z d) e u [last] xs ∧
      (follow C z (message S z (generate S z (d.key e)).2) xs).1 = List.ofFn J := by
  intro last
  obtain ⟨xs, path⟩ := (passage_iff (header C z d) u [last]).mp hd
  refine ⟨xs, path, ?_⟩
  have h := passage_value hp hs d path
  rw [show encoded C z d (.leaf e) = message S z (generate S z (d.key e)).2 by
    rw [encoded, name, pair_eq hp]] at h
  rw [h, follow, follow]
  dsimp only [last]
  rw [header_key]
  exact round_trip hp hs d.last (d.key (name u)) J

theorem edge_step (ok : Wired n t) (hv : 2 ≤ v) (bound : v < 2 * n) :
    openBox C z (encoded C z d (t v)) ((header C z d (t (v / 2))).boxes (side v)) =
      encoded C z d (t (v / 2)) := by
  have hi : v / 2 ∈ parents n := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  obtain ⟨a, ha⟩ := ok (v / 2) hi
  rw [ha]
  simpa only [child_at] using
    parent_step hp hs d a (t (2 * (v / 2))) (t (2 * (v / 2) + 1)) (side v)

theorem from_position {v : ℕ} (ok : Wired n t) (hv : 0 < v) (bound : v < 2 * n) :
    (receive C z (publish C z d t (List.ofFn J)) v (encoded C z d (t v))).1 = List.ofFn J := by
  by_cases high : 2 ≤ v
  · rw [receive, route, dite_eq_left high, follow]
    change (receive C z (publish C z d t (List.ofFn J)) (v / 2)
      (openBox C z (encoded C z d (t v)) ((header C z d (t (v / 2))).boxes (side v)))).1 = _
    rw [edge_step hp hs d ok high bound]
    exact from_position (v := v / 2) ok (by omega) (by omega)
  · rw [show v = 1 by omega, receive, route, dite_eq_right (by decide), follow, follow]
    change openBox C z (encoded C z d (t 1))
      (makeBox C z (pair C z d.last) (header C z d (t 1)).pk (List.ofFn J)) = _
    rw [header_key]
    exact round_trip hp hs d.last (d.key (name (t 1))) J
termination_by v
decreasing_by omega

theorem from_leaf (ok : Wired n t) (hv : v ∈ leaves n) (he : t v = .leaf e) :
    receive C z (publish C z d t (List.ofFn J)) v
      (message S z (generate S z (d.key e)).2) = (List.ofFn J, Nat.log 2 v + 1) := by
  obtain ⟨lo, hi⟩ := leaf_iff.mp hv
  apply Prod.ext
  · have h := from_position hp hs d J ok (v := v) (by omega) hi
    rw [he, encoded, name, pair_eq hp] at h
    exact h
  · exact receive_count ..

omit hp hs in

def RealLeaves (n : ℕ) (t : Layout α) : Prop :=
  ∀ v ∈ leaves n, ∃ e, t v = .leaf e

omit hp hs in
theorem leaf_address (ok : Wired n t) (hn : 0 < n) (real : RealLeaves n t) :
    (t 1).dep e ↔ ∃ v ∈ leaves n, t v = .leaf e := by
  rw [ok.dep_iff hn]
  constructor
  · rintro ⟨j, hj, hd⟩
    obtain ⟨a, ha⟩ := real j hj
    rw [ha, Node.dep] at hd
    exact ⟨j, hj, hd.symm ▸ ha⟩
  · rintro ⟨j, hj, ha⟩
    exact ⟨j, hj, by rw [ha, Node.dep]⟩

theorem from_dep (ok : Wired n t) (hn : 0 < n) (real : RealLeaves n t)
    (hd : (t 1).dep e) :
    ∃ v ∈ leaves n, t v = .leaf e ∧
      receive C z (publish C z d t (List.ofFn J)) v
        (message S z (generate S z (d.key e)).2) = (List.ofFn J, Nat.log 2 v + 1) ∧
      Nat.log 2 v + 1 ≤ Nat.clog 2 n + 1 := by
  obtain ⟨i, hi, he⟩ := (leaf_address ok hn real).mp hd
  refine ⟨i, hi, he, from_leaf hp hs d J ok hi he, ?_⟩
  rw [← Heap.length]
  exact Nat.add_le_add_right (depth (leaf_iff.mp hi).2) 1

omit hp hs

theorem public_path {m q r : ℕ → ℕ} (p : Frontier.Inputs S W m q r)
    (ok : Wired n t) (hv : v ∈ leaves n) (he : t v = .leaf e)
    {xs : List Box} (hx : xs = route (publish p.program z d t (List.ofFn J)) v) :
    follow p.program z (message S z (generate S z (d.key e)).2) xs =
      (List.ofFn J, Nat.log 2 v + 1) ∧ xs.length ≤ Nat.clog 2 n + 1 := by
  subst xs
  refine ⟨from_leaf p.good.keys p.good.share d J ok hv he, ?_⟩
  rw [route_length, ← Heap.length]
  exact Nat.add_le_add_right (depth (leaf_iff.mp hv).2) 1

namespace RealLeaves

theorem empty (t : Layout α) : RealLeaves 0 t := by
  intro i hi
  rw [leaf_iff] at hi
  omega

theorem build (h : RealLeaves n t) (dirty : Finset ℕ) (nm : ℕ → α) :
    RealLeaves n (Heap.build n t dirty nm) := by
  intro i hi
  rw [build_leaf nm (leaf_iff.mp hi).1]
  exact h i hi

theorem rotate (h : RealLeaves n t) (v : ℕ) (e : α) (nm : ℕ → α) :
    RealLeaves n (Heap.rotate t n v e nm) := by
  intro i hi
  rw [rotate_leaf nm e hi]
  split
  · exact ⟨e, rfl⟩
  · exact h i hi

theorem grow (h : RealLeaves n t) (e : α) (nm : ℕ → α) :
    RealLeaves (n + 1) (Heap.grow t n e nm) := by
  intro i hi
  rw [grow_leaf nm e hi]
  rw [leaf_iff] at hi
  split
  · exact ⟨e, rfl⟩
  split
  · exact h n (leaf_iff.mpr (by omega))
  · exact h i (leaf_iff.mpr (by omega))

theorem shrink (h : RealLeaves n t) (hv : v ∈ leaves n) (nm : ℕ → α) :
    RealLeaves (n - 1) (Heap.shrink t n v nm) := by
  intro i hi
  rw [shrink_leaf nm hi]
  exact h _ (beforeShrink_ok hv hi).1

end RealLeaves

end BeeKEMVariants.Dynamic.Open
