import Scratch.BeeKEMPPT.ScalarSeed
import Scratch.BeeKEMPPT.Research.matrix.RecordMachine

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
