module

public import Proofs.BeeKEM.PPT.Scalar.Transfer
public import Proofs.BeeKEM.PPT.Frontier.Fields
public import Proofs.BeeKEM.PPT.Scalar.Product
public import Proofs.BeeKEM.PPT.Scalar.Keys

@[expose] public section

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

open PPT PPT.Frontier Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : ℕ → Suite} {bits : ℕ → ℕ}

def write (S : Setup P bits) (W : Wire P) (z : ℕ) {D N : ℕ}
    (a : Packet (P z) D N) : Word :=
  pair (pair (arr fun i ↦ pairCode S W z (a.old i)) (publicCode W z a.focus))
    (arr fun j ↦ cipherCode W z (a.cells j))

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record

open IdealSecret Finset
open scoped BigOperators

variable {I X Y : Type} {c : ℕ}

def move (t : X → Bits c) : Equiv.Perm (X → Bits c) where
  toFun v x := add (t x) (v x)
  invFun v x := add (t x) (v x)
  left_inv v := by funext x; exact add_add (t x) _
  right_inv v := by funext x; exact add_add (t x) _

theorem slide [Fintype X] [DecidableEq X] (f : I → X) (d : I → Bits c)
    (h : Function.FactorsThrough d f) (score : (I → Bits c) → ℝ) :
    (𝔼 v : (X → Bits c), score (fun i => add (d i) (v (f i)))) =
      𝔼 v : (X → Bits c), score (v ∘ f) := by
  let t := Function.extend f d (fun _ _ => false)
  refine Fintype.expect_equiv (move t) _ _ fun v => congrArg score ?_
  funext i
  exact congrArg (fun x => add x (v (f i))) (h.extend_apply (fun _ _ => false) i).symm

theorem reindex [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (f : I → X) (g : I → Y) (h : ∀ i j, f i = f j ↔ g i = g j)
    (score : (I → Bits c) → ℝ) :
    (𝔼 v : (X → Bits c), score (v ∘ f)) = 𝔼 w : (Y → Bits c), score (w ∘ g) := by
  calc
    _ = 𝔼 w : (Y → Bits c), 𝔼 v : (X → Bits c),
        score (fun i => add (w (g i)) (v (f i))) := by
      rw [← Fintype.expect_const (ι := Y → Bits c) (𝔼 v : (X → Bits c), score (v ∘ f))]
      refine expect_congr rfl fun w _ => Eq.symm ?_
      exact slide f (w ∘ g) (fun i j e => congrArg w ((h i j).mp e)) score
    _ = 𝔼 v : (X → Bits c), 𝔼 w : (Y → Bits c),
        score (fun i => add (w (g i)) (v (f i))) := expect_comm _ _ _
    _ = _ := by
      rw [← Fintype.expect_const (ι := X → Bits c) (𝔼 w : (Y → Bits c), score (w ∘ g))]
      refine expect_congr rfl fun v _ => ?_
      rw [← slide g (v ∘ f) (fun i j e => congrArg v ((h i j).mpr e)) score]
      refine expect_congr rfl fun w _ => congrArg score ?_
      funext i
      exact add_comm _ _

variable {D N : ℕ} {K : Type} [DecidableEq K]

def first (a : Fin N → K) (i : Fin N) : Fin N :=
  let s := univ.filter fun j => a j = a i
  s.min' ⟨i, by simp [s]⟩

theorem at_first (a : Fin N → K) (i : Fin N) :
    a (first a i) = a i :=
  (mem_filter.mp (min'_mem (univ.filter fun j => a j = a i) ⟨i, by simp⟩)).2

theorem first_iff (a : Fin N → K) (i j : Fin N) :
    first a i = first a j ↔ a i = a j := by
  constructor
  · intro h
    exact (at_first a i).symm.trans ((congrArg a h).trans (at_first a j))
  · intro h
    unfold first
    simp only [h]

theorem first_le (a : Fin N → K) {i j : Fin N} (h : a j = a i) :
    first a i ≤ j :=
  min'_le _ _ (by simp [h])

def wide (a : Fin N → K) (v : Fin N → Fin D) (i : Fin N) :=
  (v i, first a i)

def thin (a : Fin N → K) (v : Fin N → Fin D) :=
  first (fun i => (v i, a i))

theorem same_addresses (a : Fin N → K) (v : Fin N → Fin D) (i j : Fin N) :
    wide a v i = wide a v j ↔ thin a v i = thin a v j := by
  simp only [wide, thin, first_iff, Prod.mk.injEq]

theorem selected_law (a : Fin N → K) (v : Fin N → Fin D) (score : (Fin N → Bits c) → ℝ) :
    (𝔼 t : (Fin D × Fin N → Bits c), score (t ∘ wide a v)) =
      𝔼 u : (Fin N → Bits c), score (u ∘ thin a v) :=
  reindex _ _ (same_addresses a v) score

variable {P : Suite} {b n l : ℕ} {State : Type}
abbrev Pairs (P : Suite) (u : ℕ) := Fin u → P.PK × P.SK
abbrev Coins (D N c : ℕ) := Fin D × Fin N → Bits c

def pick (a : Fin N → K) (t : Coins D N c) (j : Fin D) (p : K) : Bits c :=
  let s := univ.filter fun i => a i = p
  if h : s.Nonempty then t (j, s.min' h) else fun _ => false

theorem pick_old (a : Fin N → K) (t : Coins D N c) (j : Fin D) (i : Fin N) :
    pick a t j (a i) = t (j, first a i) := by
  unfold pick
  exact dite_eq_left ⟨i, by simp⟩

def pubs (r : Pairs P N) (i : Fin N) : P.PK := (r i).1

def make (coin : Bits c → P.Coins) (r : Pairs P N) (f : Pairs P D)
    (t : Coins D N c) : Seed P D N :=
  ⟨r, f, fun j p => coin (pick (pubs r) t j p)⟩

def deliver (coin : Bits c → P.Coins) (r : Pairs P N) (f : Pairs P D) (m : P.SK)
    (v : Fin N → Fin D) (t : Fin N → Bits c) (i : Fin N) : P.CT :=
  let j := v i
  let msg := if h : j.val + 1 < D then (f ⟨j.val+1,h⟩).2 else m
  P.enc (P.share (pubs r i) (f j).2) msg (coin (t i))

theorem deliver_wide (coin : Bits c → P.Coins) (r : Pairs P N) (f : Pairs P D)
    (t : Coins D N c) (m : P.SK) (v : Fin N → Fin D) :
    (fun i => (row (make coin r f t) m).cells (v i) i) =
      deliver coin r f m v (t ∘ wide (pubs r) v) := by
  funext i
  simp only [row, make, deliver]
  rw [show (r i).1 = pubs r i from rfl, pick_old]
  rfl

def chosen (coin : Bits c → P.Coins) (z : Player P D N b State) (q p : P.PK)
    (r : Pairs P N) (f : Pairs P D) (m : P.SK) (u : Fin N → Bits c) : Bits b → ℝ :=
  let h := z.plan q r
  z.run h.1 (pubs f) p (deliver coin r f m h.2 (u ∘ thin (pubs r) h.2))

theorem project_law (coin : Bits c → P.Coins) (z : Player P D N b State) (q p : P.PK)
    (r : Pairs P N) (f : Pairs P D) (m : P.SK) (score : (Bits b → ℝ) → ℝ) :
    (𝔼 t : Coins D N c, score (project z q p (row (make coin r f t) m))) =
      𝔼 u, score (chosen coin z q p r f m u) := by
  let h := z.plan q r
  let g := fun w => score (z.run h.1 (pubs f) p (deliver coin r f m h.2 w))
  refine Eq.trans ?_ (selected_law (pubs r) h.2 g)
  refine expect_congr rfl fun t _ => congrArg score ?_
  exact congrArg (z.run h.1 (pubs f) p) (deliver_wide coin r f t m h.2)

abbrev length (D N l c : ℕ) := N*l + (D*l + (D*N)*c)

abbrev Samples (D N l c : ℕ) := Tail N l × Tail D l × Coins D N c

def flatten (D N c : ℕ) : Bits (D*N*c) ≃ Coins D N c :=
  (Product.vector (D*N) c).trans
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Bits c)))

def unpack (D N l c : ℕ) : Bits (length D N l c) ≃ Samples D N l c :=
  (Product.cut (N*l) (D*l+D*N*c)).trans
    ((Product.vector N l).prodCongr
      ((Product.cut (D*l) (D*N*c)).trans ((Product.vector D l).prodCongr (flatten D N c))))

def seed (D N : ℕ) (pair : Bits l → P.PK × P.SK) (coin : Bits c → P.Coins)
    (t : Bits (length D N l c)) : Seed P D N :=
  let u := unpack D N l c t
  make coin (pair ∘ u.1) (pair ∘ u.2.1) u.2.2

def payload (pair : Bits l → P.PK × P.SK) (coin : Bits c → P.Coins)
    (write : Packet P D N → Tail n b) : Product.Payload P n b where
  D := D
  N := N
  length := length D N l c
  seed := seed D N pair coin
  write := write

theorem seed_law (pair : Bits l → P.PK × P.SK) (coin : Bits c → P.Coins)
    (z : Player P D N b State) (q p : P.PK) (m : P.SK) (score : (Bits b → ℝ) → ℝ) :
    (𝔼 t, score (project z q p (row (seed D N pair coin t) m))) =
      𝔼 x : Tail N l, 𝔼 y : Tail D l, 𝔼 u,
        score (chosen coin z q p (pair ∘ x) (pair ∘ y) m u) := by
  let g := fun w : Samples D N l c =>
    score (project z q p (row (make coin (pair ∘ w.1) (pair ∘ w.2.1) w.2.2) m))
  refine (Fintype.expect_equiv (unpack D N l c) _ g (fun _ => rfl)).trans ?_
  refine (uniform_product g).trans ?_
  refine expect_congr rfl fun x _ => ?_
  refine (uniform_product (fun w => g (x, w))).trans ?_
  refine expect_congr rfl fun y _ => ?_
  exact project_law coin z q p (pair ∘ x) (pair ∘ y) m score

end Proofs.BeeKEM.Security.ScalarTransfer.Record

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Product (part part_time vector)

def old (C : Local) (z N l i : ℕ) (t : Word) : Word × Word :=
  C.pair (z, part l i (t.take (N*l)))

def fresh (C : Local) (z D N l j : ℕ) (t : Word) : Word × Word :=
  C.pair (z, part l j ((t.drop (N*l)).take (D*l)))

def address (C : Local) (z N l i : ℕ) (t : Word) : ℕ :=
  let pk := (old C z N l i t).1
  ((List.range N).find? (fun k ↦ decide ((old C z N l k t).1 = pk))).getD i

def draw (D N l c j a : ℕ) (t : Word) : Word :=
  part c (a + N*j) ((t.drop (N*l)).drop (D*l))

def text (C : Local) (z D N l j : ℕ) (x t : Word) : Word :=
  if j + 1 < D then (fresh C z D N l (j+1) t).2 else x

def cell (C : Local) (z D N l c j i : ℕ) (x t : Word) : Word :=
  let key := C.share (z, (old C z N l i t).1, (fresh C z D N l j t).2)
  let coins := draw D N l c j (address C z N l i t) t
  C.encrypt (((z, text C z D N l j x t), key), coins)

variable {A : Type} {e : A ↪ Word} {C : Local}
  {z D N l c j i a : A → ℕ} {x t : A → Word}

theorem old_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hN : ComputableInPolyTime N e encUnary) (hl : ComputableInPolyTime l e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ old C (z b) (N b) (l b) (i b) (t b))
      e (encProd encBits encBits) :=
  ht.pair.comp (hz.prod (part_time hl hi (take_time htape (unary_mul' hN hl))))

theorem fresh_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ fresh C (z b) (D b) (N b) (l b) (j b) (t b))
      e (encProd encBits encBits) :=
  ht.pair.comp (hz.prod (part_time hl hj
    (take_time (bitsDropWithInput htape (unary_mul' hN hl)) (unary_mul' hD hl))))

theorem address_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hN : ComputableInPolyTime N e encUnary) (hl : ComputableInPolyTime l e encUnary)
    (hi : ComputableInPolyTime i e encUnary) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ address C (z b) (N b) (l b) (i b) (t b)) e encUnary := by
  have key := (old_time ht hz hN hl hi htape).fst'
  have b := ComputableInPolyTime.fst e encUnary
  have k := ComputableInPolyTime.snd e encUnary
  have other := (old_time ht (hz.comp b) (hN.comp b) (hl.comp b) k (htape.comp b)).fst'
  exact optionGetDWithInput (findWith (other.decide_eq' (key.comp b)) id' (unary_range' hN)) hi

theorem draw_time (hD : ComputableInPolyTime D e encUnary)
    (hN : ComputableInPolyTime N e encUnary) (hl : ComputableInPolyTime l e encUnary)
    (hc : ComputableInPolyTime c e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (ha : ComputableInPolyTime a e encUnary) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ draw (D b) (N b) (l b) (c b) (j b) (a b) (t b)) e encBits :=
  part_time hc (unary_add' ha (unary_mul' hN hj))
    (bitsDropWithInput (bitsDropWithInput htape (unary_mul' hN hl)) (unary_mul' hD hl))

theorem text_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hj : ComputableInPolyTime j e encUnary)
    (hx : ComputableInPolyTime x e encBits) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ text C (z b) (D b) (N b) (l b) (j b) (x b) (t b))
      e encBits := by
  have next := unary_add' hj (.const 1)
  exact (unary_lt' next hD).ite_decide (fresh_time ht hz hD hN hl next htape).snd' hx

theorem cell_time (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hc : ComputableInPolyTime c e encUnary)
    (hj : ComputableInPolyTime j e encUnary) (hi : ComputableInPolyTime i e encUnary)
    (hx : ComputableInPolyTime x e encBits) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun b ↦ cell C (z b) (D b) (N b) (l b) (c b) (j b) (i b) (x b) (t b))
      e encBits := by
  have pub := (old_time ht hz hN hl hi htape).fst'
  have sec := (fresh_time ht hz hD hN hl hj htape).snd'
  have key := ht.share.comp (hz.prod (pub.prod sec))
  have msg := text_time ht hz hD hN hl hj hx htape
  have coins := draw_time hD hN hl hc hj (address_time ht hz hN hl hi htape) htape
  exact ht.encrypt.comp (((hz.prod msg).prod key).prod coins)

theorem vector_part {n b : ℕ} (t : Bits (n*b)) (i : Fin n) :
    part b i.val (List.ofFn t) = List.ofFn (vector n b t i) := by
  have h := Nat.mul_le_mul_right b i.isLt
  rw [Nat.succ_mul] at h
  unfold part
  apply List.ext_getElem
  · simp only [List.length_take, List.length_drop, List.length_ofFn, min_eq_left_iff]
    omega
  intro j hj hj'
  rw [List.getElem_take, List.getElem_drop, List.getElem_ofFn, List.getElem_ofFn]
  change t _ = t (finProdFinEquiv (i, ⟨j,_⟩))
  apply congrArg t
  apply Fin.ext
  simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

open IdealSecret PPT PPT.Frontier Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open KeyLaw (split_left split_right)

theorem draw_value {D N l c : ℕ} (t : Bits (length D N l c)) (j : Fin D) (a : Fin N) :
    draw D N l c j.val a.val (List.ofFn t) = List.ofFn ((unpack D N l c t).2.2 (j,a)) := by
  rw [draw, split_right, split_right]
  exact vector_part _ (finProdFinEquiv (j,a))

theorem scan {K : Type} [DecidableEq K] {N : ℕ} (e : K ↪ Word) (v : Fin N → K)
    (f : ℕ → Word) (i : Fin N) (ok : ∀ k : Fin N, f k.val = e (v k)) :
    (List.range N).find? (fun k ↦ decide (f k = f i.val)) = some (first v i).val := by
  refine List.find?_range_eq_some.mpr ⟨?_, List.mem_range.mpr (first v i).isLt, ?_⟩
  · simp only [decide_eq_true_eq, ok, at_first]
  · intro k hk
    have ha : k < N := hk.trans (first v i).isLt
    let u : Fin N := ⟨k, ha⟩
    have miss : v u ≠ v i := fun h ↦ (Nat.not_le.mpr hk) (first_le v h)
    change (!decide (f u.val = f i.val)) = true
    simp only [ok, e.injective.eq_iff, miss, decide_false, Bool.not_false]

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

abbrev Tape (S : Setup P bits) (z D N : ℕ) :=
  Bits (length D N (S.pairs z).length (S.coins z).length)

abbrev source (S : Setup P bits) (z D N : ℕ) (t : Tape S z D N) : Seed (P z) D N :=
  seed D N (fun u ↦ ((S.pairs z).run u).value) (fun u ↦ ((S.coins z).run u).value) t

theorem old_value (p : Inputs S W m q r) (z D N : ℕ) (i : Fin N) (t : Tape S z D N) :
    old p.program z N (S.pairs z).length i.val (List.ofFn t) =
      (W.pk z ((source S z D N t).old i).1, message S z ((source S z D N t).old i).2) := by
  rw [old, split_left, vector_part]
  exact p.good.keys z _

theorem fresh_value (p : Inputs S W m q r) (z D N : ℕ) (j : Fin D) (t : Tape S z D N) :
    fresh p.program z D N (S.pairs z).length j.val (List.ofFn t) =
      (W.pk z ((source S z D N t).focus j).1, message S z ((source S z D N t).focus j).2) := by
  rw [fresh, split_right, split_left, vector_part]
  exact p.good.keys z _

theorem address_value (p : Inputs S W m q r) (z D N : ℕ) (i : Fin N) (t : Tape S z D N) :
    address p.program z N (S.pairs z).length i.val (List.ofFn t) =
      (first (pubs (source S z D N t).old) i).val := by
  let f := fun k ↦ (old p.program z N (S.pairs z).length k (List.ofFn t)).1
  have h := scan (W.pk z) (pubs (source S z D N t).old) f i
    (fun k ↦ congrArg Prod.fst (old_value p z D N k t))
  exact congrArg (fun o ↦ o.getD i.val) h

theorem text_value (p : Inputs S W m q r) (z D N : ℕ) (j : Fin D) (x : (P z).SK)
    (t : Tape S z D N) :
    text p.program z D N (S.pairs z).length j.val (message S z x) (List.ofFn t) =
      message S z (if h : j.val+1 < D then ((source S z D N t).focus ⟨j.val+1,h⟩).2
        else x) := by
  unfold text
  split
  · rename_i h
    exact congrArg Prod.snd (fresh_value p z D N ⟨j.val+1,h⟩ t)
  · rfl

theorem coin_value (S : Setup P bits) (z D N : ℕ) (j : Fin D) (i : Fin N)
    (t : Tape S z D N) :
    let s := source S z D N t
    let u := unpack D N (S.pairs z).length (S.coins z).length t
    ((S.coins z).run (u.2.2 (j,first (pubs s.old) i))).value =
      s.coin j (s.old i).1 := by
  let s := source S z D N t
  let u := unpack D N (S.pairs z).length (S.coins z).length t
  exact congrArg (fun w ↦ ((S.coins z).run w).value) (pick_old (pubs s.old) u.2.2 j i).symm

theorem cell_value (p : Inputs S W m q r) (z D N : ℕ) (j : Fin D) (i : Fin N)
    (x : (P z).SK) (t : Tape S z D N) :
    cell p.program z D N (S.pairs z).length (S.coins z).length j.val i.val
      (message S z x) (List.ofFn t) = W.ct z ((row (source S z D N t) x).cells j i) := by
  dsimp only [cell]
  rw [address_value p z D N i t, draw_value, old_value p z D N i t, fresh_value p z D N j t,
    text_value p z D N j x t, p.good.share, p.good.encrypt, Setup.enc,
    Equiv.symm_apply_apply, coin_value S z D N j i t]
  rfl

theorem length_time {A : Type} {e : A ↪ Word} {D N l c : A → ℕ}
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hc : ComputableInPolyTime c e encUnary) :
    ComputableInPolyTime (fun a ↦ length (D a) (N a) (l a) (c a)) e encUnary :=
  unary_add' (unary_mul' hN hl) (unary_add' (unary_mul' hD hl)
    (unary_mul' (unary_mul' hD hN) hc))

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

open IdealSecret PPT PPT.Frontier Fields Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def words (C : Local) (z D N l c : ℕ) (x t : Word) : Word :=
  let prev := tab N fun i ↦
    let a := old C z N l i t
    pair a.1 a.2
  let keys := tab D fun j ↦ (fresh C z D N l j t).1
  let rows := tab D fun j ↦ tab N fun i ↦ cell C z D N l c j i x t
  pair (pair prev keys) rows

theorem words_time {A : Type} {e : A ↪ Word} {C : Local}
    {z D N l c : A → ℕ} {x t : A → Word}
    (ht : LocalTime C) (hz : ComputableInPolyTime z e encUnary)
    (hD : ComputableInPolyTime D e encUnary) (hN : ComputableInPolyTime N e encUnary)
    (hl : ComputableInPolyTime l e encUnary) (hc : ComputableInPolyTime c e encUnary)
    (hx : ComputableInPolyTime x e encBits) (htape : ComputableInPolyTime t e encBits) :
    ComputableInPolyTime (fun a ↦ words C (z a) (D a) (N a) (l a) (c a) (x a) (t a))
      e encBits := by
  have a := ComputableInPolyTime.fst e encUnary
  have k := ComputableInPolyTime.snd e encUnary
  have prev := old_time ht (hz.comp a) (hN.comp a) (hl.comp a) k (htape.comp a)
  have keys := fresh_time ht (hz.comp a) (hD.comp a) (hN.comp a) (hl.comp a) k (htape.comp a)
  have aj := ComputableInPolyTime.fst (encProd e encUnary) encUnary
  have i := ComputableInPolyTime.snd (encProd e encUnary) encUnary
  have b := a.comp aj
  have one := cell_time ht (hz.comp b) (hD.comp b) (hN.comp b) (hl.comp b) (hc.comp b)
    (k.comp aj) i (hx.comp b) (htape.comp b)
  let f := fun a j i ↦ cell C (z a) (D a) (N a) (l a) (c a) j i (x a) (t a)
  have rows := tab_time (f := fun u : A × ℕ ↦ f u.1 u.2) (hN.comp a) one
  let g := fun a i ↦ old C (z a) (N a) (l a) i (t a)
  exact pair_time (pair_time
    (tab_time (f := fun a i ↦ pair (g a i).1 (g a i).2) hN (pair_time prev.fst' prev.snd'))
    (tab_time (f := fun a j ↦ (fresh C (z a) (D a) (N a) (l a) j (t a)).1) hD keys.fst'))
    (tab_time (f := fun a j ↦ tab (N a) (f a j)) hD rows)

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem words_value (p : Inputs S W m q r) (z D N : ℕ) (x : (P z).SK)
    (t : Tape S z D N) :
    words p.program z D N (S.pairs z).length (S.coins z).length
      (message S z x) (List.ofFn t) = write S W z (row (source S z D N t) x) := by
  dsimp only [words, write, publicCode, cipherCode]
  refine congrArg₂ pair (congrArg₂ pair (tab_eq fun i ↦ ?_) (tab_eq fun j ↦ ?_))
    (tab_eq fun j ↦ tab_eq fun i ↦ cell_value p z D N j i x t)
  · rw [old_value p z D N i t]
    rfl
  · exact congrArg Prod.fst (fresh_value p z D N j t)

abbrev tapeLength (S : Setup P bits) (D N : ℕ → ℕ) (z : ℕ) :=
  length (D z) (N z) (S.pairs z).length (S.coins z).length

def run (S : Setup P bits) (C : Local) (D N : ℕ → ℕ) (a : ℕ × Word × Word) : Word :=
  words C a.1 (D a.1) (N a.1) (S.pairs a.1).length (S.coins a.1).length a.2.1 a.2.2

variable {D N : ℕ → ℕ}

theorem hl (p : Inputs S W m q r) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (tapeLength S D N) encUnary encUnary :=
  length_time hD hN p.size.pairs p.size.coins

theorem time (p : Inputs S W m q r) (hD : ComputableInPolyTime D encUnary encUnary)
    (hN : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (run S p.program D N) (encProd encUnary (encProd encBits encBits))
      encBits := by
  have z := ComputableInPolyTime.fst encUnary (encProd encBits encBits)
  have v := ComputableInPolyTime.snd encUnary (encProd encBits encBits)
  exact words_time p.good.time z (hD.comp z) (hN.comp z) (p.size.pairs.comp z)
    (p.size.coins.comp z) v.fst' v.snd'

theorem ok (p : Inputs S W m q r) (D N : ℕ → ℕ) (z : ℕ) (x : (P z).SK)
    (t : Bits (tapeLength S D N z)) :
    run S p.program D N (z, message S z x, List.ofFn t) =
      write S W z (row (source S z (D z) (N z) t) x) :=
  words_value p z (D z) (N z) x t

end Proofs.BeeKEM.Security.ScalarTransfer.Record.Machine

end
