module

public import Proofs.BeeKEM.PPT.Frontier.TreeGrow

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide TreeStack

variable {P : Nat → Suite} {M : Nat} {A : Type} {enc : A ↪ Word}

namespace TreeStack

variable {E : Type} {W : Wire P} {z n : Nat} {t : Tree (User M) (P z)}

def wordsOf (encode : E → Word) (xs : List E) : Word := encList encBits (xs.map encode)

theorem wordsOf_cons (e : E → Word) (a : E) (xs : List E) :
    (wordsOf e (a :: xs)).length = (one (e a)).length + (wordsOf e xs).length := by
  simp only [wordsOf, List.map_cons, size_one, encList_cons, List.length_append,
    length_delimit, encBits_apply]

theorem occupied_length (W : Wire P) (z : Nat) (t : Tree (User M) (P z)) :
    occupied t ≤ (treeCode W z t).length := by
  induction t with
  | empty => exact Nat.zero_le _
  | tomb | leaf => exact size_pos _ _ _
  | node l r vs il ir =>
    rw [occupied, code_node_length]
    omega

theorem depth_cost (ht : Fits t n) : 18 * 2^t.depth ≤ 36 * (n+2) := by
  have le : t.depth ≤ Nat.clog 2 (n+2) := by
    rw [ht.height]
    exact Nat.clog_mono_right _ (Nat.succ_le_succ ht.used)
  have a := Nat.pow_le_pow_right (by decide : 0 < 2) le
  have b := Nat.pow_pred_clog_lt_self 2 (show 1 < n+2 by omega)
  have d := Nat.clog_pos (by decide : 1 < 2) (show 1 < n+2 by omega)
  have p : 2 ^ Nat.clog 2 (n+2) = 2 ^ (Nat.clog 2 (n+2)).pred * 2 := by
    rw [← Nat.pow_succ, Nat.succ_pred_eq_of_pos d]
  omega

def limit (t : Word) (xs : List Word) : Nat :=
  37 * t.length + 72 + 54 * (encList encBits xs).length

def loop (f : Word → Word → Word) (t : Word) (xs : List Word) : Word :=
  let cap := limit t xs
  xs.foldl (fun a x ↦ (f a x).take cap) t

structure Realizes (W : Wire P) (z : Nat) (e : E → Word)
    (g : Tree (User M) (P z) → E → Tree (User M) (P z)) (f : Word → Word → Word) : Prop where
  step : ∀ {t n}, Fits t n → ∀ x, f (treeCode W z t) (e x) = treeCode W z (g t x)
  fits : ∀ {t n}, Fits t n → ∀ x, Fits (g t x) (n + (one (e x)).length)
  charge : ∀ {t n}, Fits t n → ∀ x,
    (treeCode W z (g t x)).length + 18 * 2^t.depth ≤
      (treeCode W z t).length + 18 * (one (e x)).length + 18 * 2^(g t x).depth

namespace Realizes

variable {e : E → Word} {g : Tree (User M) (P z) → E → Tree (User M) (P z)}
    {f : Word → Word → Word} (ok : Realizes W z e g f)

include ok

theorem bound (ht : Fits t n) (xs : List E) :
    (treeCode W z (xs.foldl g t)).length + 18 * 2^t.depth ≤
      (treeCode W z t).length + 18 * (wordsOf e xs).length + 18 * 2^(xs.foldl g t).depth := by
  induction xs generalizing t n with
  | nil => exact le_rfl
  | cons x xs ih =>
    have h := ok.charge ht x
    have b := ih (ok.fits ht x)
    rw [List.foldl_cons, wordsOf_cons]
    omega

theorem replay (ht : Fits t n) (xs : List E) (cap : Nat)
    (room : (treeCode W z t).length + 36 * (n+2) + 54 * (wordsOf e xs).length ≤
      cap + 18 * 2^t.depth) :
    (xs.map e).foldl (fun a x ↦ (f a x).take cap) (treeCode W z t) =
      treeCode W z (xs.foldl g t) := by
  induction xs generalizing t n with
  | nil => rfl
  | cons x xs ih =>
    have h := ok.charge ht x
    have shape := ok.fits ht x
    have depth := depth_cost shape
    rw [wordsOf_cons] at room
    have size : (treeCode W z (g t x)).length ≤ cap := by omega
    rw [List.map_cons, List.foldl_cons, ok.step ht x, List.take_of_length_le size, List.foldl_cons]
    exact ih shape (by omega)

theorem value (ht : Fits t n) (xs : List E) :
    loop f (treeCode W z t) (xs.map e) = treeCode W z (xs.foldl g t) := by
  have narrow : Fits t (treeCode W z t).length :=
    ⟨ht.perfect, (occupied_length W z t).trans (Nat.le_succ _), ht.height⟩
  exact ok.replay narrow xs _ (by unfold limit wordsOf; omega)

end Realizes

theorem loop_time {t : A → Word} {xs : A → List Word} {f : Word → Word → Word}
    (ht : ComputableInPolyTime t enc encBits)
    (hxs : ComputableInPolyTime xs enc (encList encBits))
    (hf : ComputableInPolyTime (fun p : Word × Word ↦ f p.1 p.2)
      (encProd encBits encBits) encBits) :
    ComputableInPolyTime (fun a ↦ loop f (t a) (xs a)) enc encBits := by
  have n := length_bits_comp ht
  have m := (encoding_length (encList encBits)).comp hxs
  have base := unary_add' (unary_mul' (.const 37) n) (.const 72)
  have cap := unary_add' base (unary_mul' (.const 54) m)
  have arg := ComputableInPolyTime.fst (encProd encUnary encBits) encBits
  have word := ComputableInPolyTime.snd (encProd encUnary encBits) encBits
  have st := take_time (hf.comp (arg.snd'.prod word)) arg.fst'
  exact foldlWith_of_bounded_growth (step := fun k a x ↦ (f a x).take k)
    cap hxs ht st cap.polyBounded fun _ _ _ _ ↦
      (List.length_take_le _ _).trans (Nat.le_add_left _ _)

end TreeStack

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
