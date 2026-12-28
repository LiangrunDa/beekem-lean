module

public import Proofs.BeeKEMVariants.D1.Embedding.Finite
public import Proofs.BeeKEMVariants.D1.Simulation.Boolean

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.OuterTape

open Finset Replay Controller Proofs.BeeKEM Proofs.BeeKEM.Security
open IdealSecret Oracle.OneKey.Meter ScalarTransfer UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib Cslib.Probability Turing.MultiTapeTM ComputableInPolyTime PPT PPT.Frontier
open scoped BigOperators

section Division
variable {r B n d : ℕ}

def player (r : ℕ) (w : PPT.Word) := w.take r
def table (r B n : ℕ) (w : PPT.Word) := (w.take (r+B*n)).drop r
def ideal (r B n i : ℕ) (w : PPT.Word) := Product.part n i (table r B n w)
def tail (r B n : ℕ) (w : PPT.Word) := w.drop (r+B*n)

def separate (r B n d : ℕ) :
    Bits (r+B*n+d) ≃ Outer (Bits r) B n × Bits d :=
  let e := (Product.cut r (B*n)).trans ((Equiv.refl _).prodCongr (Product.vector B n))
  (Product.cut (r+B*n) d).trans (e.prodCongr (Equiv.refl _))

theorem player_eq (B n d : ℕ) (t : Bits (r+B*n+d)) :
    player r (List.ofFn t) = List.ofFn (separate r B n d t).1.1 := by
  let x := (Product.cut (r+B*n) d t).1
  calc
    _ = ((List.ofFn t).take (r+B*n)).take r := by
      rw [player, List.take_take, min_eq_left (Nat.le_add_right r (B*n))]
    _ = (List.ofFn x).take r := congrArg (List.take r) (KeyLaw.split_left t)
    _ = _ := KeyLaw.split_left x

theorem table_eq (d : ℕ) (t : Bits (r+B*n+d)) :
    table r B n (List.ofFn t) =
      List.ofFn (Product.cut r (B*n) (Product.cut (r+B*n) d t).1).2 := by
  rw [table, KeyLaw.split_left, KeyLaw.split_right]

theorem ideal_eq (d : ℕ) (t : Bits (r+B*n+d)) (i : Fin B) :
    ideal r B n i (List.ofFn t) = List.ofFn ((separate r B n d t).1.2 i) := by
  rw [ideal, table_eq]
  exact ScalarTransfer.Record.Machine.vector_part _ _

theorem tail_eq (d : ℕ) (t : Bits (r+B*n+d)) :
    tail r B n (List.ofFn t) = List.ofFn (separate r B n d t).2 :=
  KeyLaw.split_right t

def words (r B n : ℕ) (w : PPT.Word) : Coins B (Bits n) :=
  fun i ↦ KeyLaw.readBits n (ideal r B n i w)

theorem words_eq (d : ℕ) (t : Bits (r+B*n+d)) :
    words r B n (List.ofFn t) = (separate r B n d t).1.2 := by
  funext i
  rw [words, ideal_eq, KeyLaw.readBits_ofFn]

theorem uniform_mean (k : ℕ) (f : PPT.Word → Bool) :
    (((PPT.toss k).map f) true).toReal = 𝔼 t : Bits k, Trials.bit (f (List.ofFn t)) := by
  rw [toss_eq, BitString.uniformList, PMF.map_comp]
  change ((Cslib.Probability.PMF.uniformOfFintype (Bits k)).bind
    (fun t ↦ PMF.pure (f (List.ofFn t))) true).toReal = _
  rw [PMF.uniformOfFintype_bind_apply_toReal, Fintype.expect_eq_sum_div_card]
  simp [Trials.bit, PMF.pure_apply, apply_ite ENNReal.toReal]

theorem join_mean (g : PPT.Word → Bool) (f : Outer (Bits r) B n → PPT.Word → Bool)
    (ok : ∀ t : Bits (r+B*n+d), g (List.ofFn t) =
      f (separate r B n d t).1 (List.ofFn (separate r B n d t).2)) :
    (((PPT.toss (r+B*n+d)).map g) true).toReal =
      𝔼 p : Outer (Bits r) B n, (((PPT.toss d).map (f p)) true).toReal := by
  simp_rw [uniform_mean]
  rw [← expect_product', univ_product_univ]
  exact Fintype.expect_equiv (separate r B n d) _ _ (fun t ↦ congrArg Trials.bit (ok t))

end Division

def height (M : ℕ) := Nat.clog 2 M + 1

abbrev width (r B R M l n : ℕ) := r + B*n + Boolean.width B R (height M) l n

theorem width_eq (r B R M l n : ℕ) :
    width r B R M l n =
      r + B*n + (3 + 2*(R-1) + (Nat.clog 2 M + 1)*R) * B * (3*(l+n)) := by
  rw [width, Boolean.width_eq, height]

section Address
variable {B Q R M r : ℕ} {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
variable {A : Type}
    (D : PPT.Word → Vault.Actor B (P z).PK (P z).SK (Bits (bits z)) A)
    (slots : Fin Q ↪ Fin B) (j : Fin Q) (s : Bool)
    (a : Address B R (Nat.clog 2 M + 1)) (v : Input (P z))

abbrev size (r B R M : ℕ) := width r B R M (S.pairs z).length (bits z)

def readWord (r : ℕ) (w : PPT.Word) : Bool :=
  let actor := D (player r w)
  let L := Vault.driver actor (offset (slots j) s) (words r B (bits z) w)
  let G := Vault.target actor (slots j)
  Boolean.reader S z L G a v (tail r B (bits z) w)

variable (d : Bits r → Vault.Actor B (P z).PK (P z).SK (Bits (bits z)) A)

theorem readWord_eq (agree : ∀ x, D (List.ofFn x) = d x)
    (t : Bits (size S z r B R M)) :
    let p := separate r B (bits z) (Boolean.count S z B R (height M)) t
    readWord S z D slots j s a v r (List.ofFn t) =
      Boolean.reader S z (clients z d slots j s p.1) (aims z d slots j p.1)
        a v (List.ofFn p.2) := by
  let c := Boolean.count S z B R (height M)
  dsimp only [readWord, clients, aims]
  rw [player_eq B (bits z) c t, agree, words_eq c t, tail_eq c t]

theorem toss_mean (agree : ∀ x, D (List.ofFn x) = d x) :
    (((PPT.toss (size S z r B R M)).map (readWord S z D slots j s a v r)) true).toReal =
      addressTest S z d slots R M j s a v := by
  let c := Boolean.count S z B R (height M)
  let f := fun p : Outer (Bits r) B (bits z) ↦
    Boolean.reader S z (clients z d slots j s p) (aims z d slots j p) a v
  refine (join_mean (d := c) (readWord S z D slots j s a v r) f
    (readWord_eq S z D slots j s a v d agree)).trans ?_
  unfold addressTest Embedding.reader
  exact expect_congr Boolean.sameUniv fun p _ ↦
    Boolean.toss_mean S z (clients z d slots j s p) (aims z d slots j p) a v

theorem word_mean (r : ℕ) :
    (((PPT.toss (size S z r B R M)).map (readWord S z D slots j s a v r)) true).toReal =
      addressTest S z (fun x : Bits r ↦ D (List.ofFn x)) slots R M j s a v :=
  toss_mean S z D slots j s a v _ (fun _ ↦ rfl)

theorem bits_mean :
    (((PPT.toss (size S z r B R M)).map
      (readWord S z (fun w ↦ d (KeyLaw.readBits r w)) slots j s a v r)) true).toReal =
      addressTest S z d slots R M j s a v :=
  toss_mean S z _ slots j s a v d (fun x ↦ congrArg d (KeyLaw.readBits_ofFn x))

theorem word_average (r : ℕ) :
    addressTest S z (fun x : Bits r ↦ D (List.ofFn x)) slots R M j s a v =
      𝔼 t : Bits (size S z r B R M),
        Trials.bit (readWord S z D slots j s a v r (List.ofFn t)) :=
  (word_mean S z D slots j s a v r).symm.trans (uniform_mean _ _)

theorem address_of_reader (r : ℕ) (f : PPT.Word → Bool)
    (body : ∀ t : Bits (size S z r B R M),
      f (List.ofFn t) = readWord S z D slots j s a v r (List.ofFn t)) :
    addressTest S z (fun x : Bits r ↦ D (List.ofFn x)) slots R M j s a v =
      (((PPT.toss (size S z r B R M)).map f) true).toReal := by
  rw [word_average, uniform_mean]
  exact expect_congr rfl fun t _ ↦ congrArg Trials.bit (body t).symm

end Address

section Time
variable {X : Type} {enc : X ↪ PPT.Word} {r b c m l n i : X → ℕ} {w : X → PPT.Word}

theorem width_time (hr : ComputableInPolyTime r enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hc : ComputableInPolyTime c enc encUnary)
    (hm : ComputableInPolyTime m enc encUnary) (hl : ComputableInPolyTime l enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun x ↦ width (r x) (b x) (c x) (m x) (l x) (n x)) enc encUnary :=
  unary_add' (unary_add' hr (unary_mul' hb hn))
    (Boolean.width_time hb hc (unary_add' ((unary_clog_const 2).comp hm) (.const 1)) hl hn)

theorem player_time (hr : ComputableInPolyTime r enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ player (r x) (w x)) enc encBits :=
  take_time hw hr

theorem player_bits_time (hr : ComputableInPolyTime r enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ List.ofFn (KeyLaw.readBits (r x) (player (r x) (w x))))
      enc encBits :=
  KeyLaw.fixed_time hr (player_time hr hw)

private theorem skip_time (hr : ComputableInPolyTime r enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ (w x).drop (r x)) enc encBits :=
  (bits_encList_polyTime encBool).2.comp
    ((dropUnary (encA := encBool) (encL := encList encBool)).comp
      (((bits_encList_polyTime encBool).1.comp hw).prod hr))

theorem table_time (hr : ComputableInPolyTime r enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ table (r x) (b x) (n x) (w x)) enc encBits :=
  skip_time hr (take_time hw (unary_add' hr (unary_mul' hb hn)))

theorem ideal_time (hr : ComputableInPolyTime r enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ ideal (r x) (b x) (n x) (i x) (w x)) enc encBits :=
  Product.part_time hn hi (table_time hr hb hn hw)

theorem words_time (hr : ComputableInPolyTime r enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    {k : ∀ x, Fin (b x)} (hk : ComputableInPolyTime (fun x ↦ (k x).val) enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ List.ofFn (words (r x) (b x) (n x) (w x) (k x)))
      enc encBits :=
  KeyLaw.fixed_time hn (ideal_time hr hb hn hk hw)

theorem tail_time (hr : ComputableInPolyTime r enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) (hn : ComputableInPolyTime n enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ tail (r x) (b x) (n x) (w x)) enc encBits :=
  skip_time (unary_add' hr (unary_mul' hb hn)) hw

theorem pathRow_time {k a : X → ℕ}
    (hr : ComputableInPolyTime r enc encUnary) (hb : ComputableInPolyTime b enc encUnary)
    (hc : ComputableInPolyTime c enc encUnary) (hl : ComputableInPolyTime l enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary) (hk : ComputableInPolyTime k enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (ha : ComputableInPolyTime a enc encUnary)
    (hw : ComputableInPolyTime w enc encBits) :
    ComputableInPolyTime (fun x ↦ Boolean.pathRow (3*(l x+n x)) (b x) (c x) (k x) (i x) (a x)
      (tail (r x) (b x) (n x) (w x))) enc encBits :=
  Boolean.pathRow_time (unary_mul' (.const 3) (unary_add' hl hn)) hb hc hk hi ha
    (tail_time hr hb hn hw)

end Time

end BeeKEMVariants.Dynamic.Embedding.OuterTape
