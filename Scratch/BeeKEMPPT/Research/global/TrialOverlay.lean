import Scratch.BeeKEMPPT.Research.global.GreedyPatch
import Scratch.BeeKEMPPT.Research.matrix.OriginalProgram
import Proofs.BeeKEM.PPT.Frontier.LayerPatchRoute
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Assignment (poolPublic poolPublic_value poolPublic_time)

def rotated (h d j : ℕ) (f p : Word) :=
  let x := (j+(h-d)) % (h+1)
  if x < h then Fields.get f x else p

def replace (m q h i d : ℕ) (table f p : Word) :=
  let start := focusId m q h i 0
  tab (len table) fun a ↦
    if start ≤ a ∧ a < start+h then rotated h d (a-start) f p
    else Fields.get table a

section
variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (W : Wire P) (z : ℕ)
    {m q h : ℕ} (r : Pairs (P z) (Wide.count m q h))
    (i : Wide.Slot q) (d : ℕ) (f : Fin h → (P z).PK) (p : (P z).PK)

def poolCode := arr (fun k ↦ pairCode S W z (r k))

theorem old_value : poolPublic (poolCode S W z r) = publicCode W z (allKeys (oldTable r)) := by
  have eq : allKeys (oldTable r) = pubs r := by
    funext a
    simp only [allKeys, oldTable, Equiv.apply_symm_apply]
  rw [eq]
  exact poolPublic_value S W z r

theorem rotated_value (j : Fin h) :
    rotated h d j.val (publicCode W z f) (W.pk z p) =
    W.pk z (Fin.snoc (α := fun _ : Fin (h+1) ↦ (P z).PK) f p
      (Record.Original.turn (h+1) (h-d) j.castSucc)) := by
  have e : (Record.Original.turn (h+1) (h-d) j.castSucc).val = (j.val+(h-d))%(h+1) := by
    rw [Record.Original.turn, dite_eq_left (Nat.succ_pos h)]
    change (j.val + ((h-d) % (h+1))) % (h+1) = _
    rw [Nat.mod_eq_of_lt (by omega : h-d < h+1)]
  rw [rotated, ← e]
  generalize Record.Original.turn (h+1) (h-d) j.castSucc = x
  induction x using Fin.lastCases with
  | last => simp
  | cast x => simp only [Fin.val_castSucc, x.isLt, ↓reduceIte, publicCode, get_arr, Fin.snoc_castSucc]

theorem replace_value :
    replace m q h i.val d (poolPublic (poolCode S W z r)) (publicCode W z f) (W.pk z p) =
      publicCode W z (allKeys (overlay i r d f p)) := by
  rw [old_value, replace, publicCode, len_arr]
  apply tab_eq
  intro a
  obtain ⟨x,rfl⟩ := (Wide.code m q h).surjective a
  simp only [get_arr, allKeys, Equiv.symm_apply_apply]
  by_cases prev : old i x
  · have prior := (prior_iff i x).mpr prev
    rw [ite_eq_right (fun hx ↦ (not_le_of_gt prior) hx.1)]
    rcases x with _ | ⟨_,_⟩ | ⟨s,l⟩
    · rfl
    · rfl
    · change s < i at prev
      rw [overlay, ite_eq_right prev.ne]
      rfl
  rcases x with _ | ⟨_,_⟩ | ⟨s,l⟩
  · exact (prev trivial).elim
  · exact (prev trivial).elim
  change ¬s < i at prev
  change (if focusId m q h i.val 0 ≤ (Wide.code m q h (Wide.focus s l)).val ∧
    (Wide.code m q h (Wide.focus s l)).val < focusId m q h i.val 0 + h then
    rotated h d ((Wide.code m q h (Wide.focus s l)).val - focusId m q h i.val 0)
      (publicCode W z f) (W.pk z p)
    else W.pk z (oldTable r (Wide.focus s l))) =
    W.pk z (overlay i r d f p (Wide.focus s l))
  rw [focus_id, Wide.focus, overlay]
  by_cases same : s = i
  · subst s
    rw [ite_eq_left rfl, ite_eq_left (by simp [focusId]; omega), show
      focusId m q h i.val l.val - focusId m q h i.val 0 = l.val by simp [focusId]; omega]
    exact rotated_value W z d f p l
  · have lt : i.val+1 ≤ s.val := lt_of_le_of_ne (not_lt.mp prev) (Ne.symm same)
    have far := Nat.mul_le_mul_right h lt
    rw [Nat.succ_mul] at far
    rw [ite_eq_right same, ite_eq_right (by unfold focusId; omega)]
    rfl

end
section
variable {A : Type} {enc : A ↪ Word} {m q h i d j : A → ℕ}
    {table f p : A → Word}

theorem rotated_time (hh : ComputableInPolyTime h enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hf : ComputableInPolyTime f enc encBits) (hp : ComputableInPolyTime p enc encBits) :
    ComputableInPolyTime (fun a ↦ rotated (h a) (d a) (j a) (f a) (p a)) enc encBits := by
  have x := unary_mod' (unary_add' hj (unary_sub' hh hd)) (unary_add' hh (.const 1))
  exact (unary_lt' x hh).ite_decide (get_time hf x) hp

theorem replace_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hd : ComputableInPolyTime d enc encUnary)
    (ht : ComputableInPolyTime table enc encBits)
    (hf : ComputableInPolyTime f enc encBits) (hp : ComputableInPolyTime p enc encBits) :
    ComputableInPolyTime (fun a ↦ replace (m a) (q a) (h a) (i a) (d a)
      (table a) (f a) (p a)) enc encBits := by
  refine tab_time (len_time ht) ?_
  have b := ComputableInPolyTime.fst enc encUnary
  have a := ComputableInPolyTime.snd enc encUnary
  have start := (focusId_time hm hq hh hi (.const 0)).comp b
  have test := decide_and (unary_le' start a) (unary_lt' a (unary_add' start (hh.comp b)))
  have current := rotated_time (hh.comp b) (hd.comp b) (unary_sub' a start) (hf.comp b) (hp.comp b)
  exact test.ite_decide current (get_time (ht.comp b) a)

end
#print axioms replace_value
#print axioms replace_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
