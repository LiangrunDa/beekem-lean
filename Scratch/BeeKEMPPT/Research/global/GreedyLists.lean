import Scratch.BeeKEMPPT.Research.global.GreedyRank
import Scratch.BeeKEMPPT.Research.matrix.OriginalAssign

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original

def permits (m q h i a : ℕ) :=
  decide (a < m+1) || (!decide (a < focusId m q h 0 0) && decide (a < focusId m q h i 0))

def roster (m q h i n : ℕ) := (List.range n).filter (permits m q h i)

def names (u : ℕ) (tree : Word) (j : ℕ) := Fields.list (treeSibling u j tree)

def slots (m q h i u : ℕ) (table tree : Word) :=
  assign table (roster m q h i (len table)) (requests (names u tree) (treeDepth tree))

def row (m q h i u : ℕ) (table tree : Word) (j : ℕ) :=
  if (names u tree j).isEmpty then [spareId m h i j]
  else portion (names u tree) (slots m q h i u table tree) j

section
variable {m q h n : ℕ} (i : Wide.Slot q)

theorem permits_value (x : Wide.Address m q h) :
    permits m q h i.val (Wide.code m q h x).val = eligible i x := by
  have earlier := prior_iff i x
  have initial := prior_iff (0 : Wide.Slot q) x
  change (Wide.code m q h x).val < focusId m q h 0 0 ↔ _ at initial
  rw [Bool.eq_iff_iff]
  simp only [permits, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_true_eq, earlier, initial]
  rcases x with a | ⟨j,l⟩ | ⟨j,l⟩
  · change (a.val < m+1 ∨ _) ↔ true = true
    exact iff_of_true (Or.inl a.isLt) rfl
  · change ((Wide.code m q h (Wide.spare j l)).val < m+1 ∨ (¬True) ∧ True) ↔ false = true
    simp [spare_id, spareId]
    omega
  · change ((Wide.code m q h (Wide.focus j l)).val < m+1 ∨ (¬j < 0) ∧ j < i) ↔
      decide (j < i) = true
    simp [focus_id, focusId]
    omega

theorem fin_range (n : ℕ) : List.range n = (List.finRange n).map Fin.val := by
  apply List.ext_getElem (by simp)
  intro _ _ _
  simp

theorem roster_value : roster m q h i.val (Wide.count m q h) =
    (available m h i).map Fin.val := by
  rw [roster, fin_range, List.filter_map, available]
  apply congrArg (List.map Fin.val)
  apply List.filter_congr
  intro a _
  obtain ⟨x,rfl⟩ := (Wide.code m q h).surjective a
  simp only [Function.comp_apply, permits_value, Equiv.symm_apply_apply]

variable {P : ℕ → Suite} (W : Wire P) (z : ℕ) (u : User m) (t : Tree (User m) (P z))
    (r : Pairs (P z) (Wide.count m q h))

theorem names_value (j : ℕ) :
    names u.val (treeCode W z t) j = (demand u t j).map (W.pk z) := by
  rw [names, treeSibling_value, TreeStack.keys]
  exact (Decoder.list Decoder.bits).decode_enc _

theorem requests_value (j : ℕ) :
    requests (names u.val (treeCode W z t)) j = (requests (demand u t) j).map (W.pk z) := by
  simp only [requests, List.map_flatMap]
  exact List.flatMap_congr fun x _ ↦ names_value W z u t x

theorem slots_value (ok : Record.Original.Covered i r u t) :
    slots m q h i.val u.val (publicCode W z (pubs r)) (treeCode W z t) =
      (matched i r u t).map Fin.val := by
  obtain ⟨ds,nd,sub,eq⟩ := ok
  have uniq : (available m h i).Nodup := (List.nodup_finRange (Wide.count m q h)).filter (eligible i ∘ (Wide.code m q h).symm)
  obtain ⟨out,e,_,_,align⟩ := GreedyPool.from_witness (pubs r) uniq nd sub eq
  rw [slots, treeDepth_value, requests_value, publicCode, len_arr, roster_value, matched, e,
    Option.getD_some]
  exact assign_value W z e align

theorem row_value (ok : Record.Original.Covered i r u t) (depth : t.depth ≤ h) (j : Fin t.depth) :
    row m q h i.val u.val (publicCode W z (pubs r)) (treeCode W z t) j.val =
      (batch i r u t depth j).map Fin.val := by
  simp only [row, names_value, List.isEmpty_map, batch, apply_ite (List.map Fin.val)]
  by_cases bad : (demand u t j.val).isEmpty = true
  · simp only [ite_eq_left bad, List.map_cons, List.map_nil, spare_id]
  · simp only [ite_eq_right bad, portion, requests_value, names_value, List.length_map, slots_value i W z u t r ok,
      List.map_take, List.map_drop]

end

section
variable {A : Type} {enc : A ↪ Word} {m q h i u j n : A → ℕ} {t table : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (ht : ComputableInPolyTime t enc encBits)
    (hb : ComputableInPolyTime table enc encBits)

include hm hq hh hi in
theorem roster_time (hn : ComputableInPolyTime n enc encUnary) :
    ComputableInPolyTime (fun a ↦ roster (m a) (q a) (h a) (i a) (n a))
      enc (encList encUnary) := by
  have b := ComputableInPolyTime.fst enc encUnary
  have x := ComputableInPolyTime.snd enc encUnary
  have first := unary_lt' x ((unary_add' hm (.const 1)).comp b)
  have second := unary_lt' x ((focusId_time hm hq hh (.const 0) (.const 0)).comp b)
  have last := unary_lt' x ((focusId_time hm hq hh hi (.const 0)).comp b)
  exact filterWith (bool_or' first (bool_and' (bool_not.comp second) last)) id' (unary_range' hn)

include hu ht in
theorem names_time (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ names (u a) (t a) (j a)) enc (encList encBits) :=
  (Decoder.list Decoder.bits).computableInPolyTime.comp (treeSibling_time hu hj ht)

include hu ht in
theorem requests_time (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ requests (names (u a) (t a)) (j a)) enc (encList encBits) := by
  have b := ComputableInPolyTime.fst enc encUnary
  exact flatMapWith (names_time (hu.comp b) (ht.comp b) (ComputableInPolyTime.snd enc encUnary)) id' (unary_range' hj)

include hm hq hh hi hu ht hb

theorem slots_time :
    ComputableInPolyTime (fun a ↦ slots (m a) (q a) (h a) (i a) (u a) (table a) (t a))
      enc (encList encUnary) :=
  assign_time hb (roster_time hm hq hh hi (len_time hb)) (requests_time hu ht (treeDepth_time ht))

theorem row_time (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun a ↦ row (m a) (q a) (h a) (i a) (u a) (table a) (t a) (j a))
      enc (encList encUnary) := by
  have ns := names_time hu ht hj
  have s := slots_time hm hq hh hi hu ht hb
  have tail := listDropWithInput s (length_list' (requests_time hu ht hj))
  have single := mapWith ((spareId_time hm hh hi hj).comp (ComputableInPolyTime.fst enc encUnary))
    id' (ComputableInPolyTime.const (encIn:=enc) (encOut:=encList encUnary) [0])
  exact ((listIsEmpty' encBits).comp ns).ite single (listTakeWithInput tail (length_list' ns))

end
#print axioms row_value
#print axioms row_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment
