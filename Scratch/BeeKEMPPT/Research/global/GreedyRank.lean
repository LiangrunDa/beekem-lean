import Scratch.BeeKEMPPT.Research.global.GreedyPool
import Scratch.BeeKEMPPT.Research.global.TrialFields
import Proofs.BeeKEM.PPT.Frontier.TreePaths
import Proofs.BeeKEM.PPT.Frontier.Recipient

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open GreedyPool

section
variable {A B : Type} [DecidableEq A] [DecidableEq B] (f : A → B)
    {pool out : List A} {ps : List B}

theorem rank (ok : GreedyPool.pick f pool ps = some out)
    {i : ℕ} {p : B} (hp : ps[i]? = some p) :
    (pool.filter (fun a ↦ decide (f a = p)))[(ps.take i).count p]? = out[i]? := by
  induction ps generalizing pool out i with
  | nil => simp at hp
  | cons x xs ih =>
    rw [GreedyPool.pick] at ok
    cases first : pool.find? (fun a ↦ decide (f a = x)) with
    | none => simp [first] at ok
    | some a =>
      rw [first] at ok
      obtain ⟨ys, tail, rfl⟩ := Option.map_eq_some_iff.mp ok
      obtain ⟨same, l, r, rfl, miss⟩ := List.find?_eq_some_iff_append.mp first
      have absent : a ∉ l := fun mem ↦ by simpa [same] using miss a mem
      have none : l.filter (fun b ↦ decide (f b = x)) = [] :=
        List.filter_eq_nil_iff.mpr fun b h ↦ by simpa using miss b h
      rw [List.erase_append_right _ absent, List.erase_cons_head] at tail
      cases i with
      | zero =>
        have hx : x = p := Option.some.inj hp
        subst p
        simp [List.filter_append, none, same]
      | succ i =>
        have e := ih tail (i:=i) hp
        rw [List.take_succ_cons, List.count_cons, List.getElem?_cons_succ]
        by_cases eq : x = p
        · subst p
          simpa [List.filter_append, none, same] using e
        · have different : f a ≠ p := by simpa [of_decide_eq_true same] using eq
          simpa [List.filter_append, different, eq] using e

end

def nth (table : Word) (pool : List ℕ) (ps : List Word) (i : ℕ) : ℕ :=
  let p := ps.getD i []
  let n := ((ps.take i).filter (fun v ↦ decide (v = p))).length
  (pool.filter (fun a ↦ decide (Fields.get table a = p))).getD n 0

def assign (table : Word) (pool : List ℕ) (ps : List Word) : List ℕ :=
  (List.range ps.length).map (nth table pool ps)

section
variable {P : ℕ → Suite} (W : Wire P) (z : ℕ) {n : ℕ}
    {pool out : List (Fin n)} {ps : List (P z).PK}

theorem assign_value {f : Fin n → (P z).PK}
    (ok : GreedyPool.pick f pool ps = some out) (same : out.map f = ps) :
    assign (publicCode W z f) (pool.map Fin.val) (ps.map (W.pk z)) = out.map Fin.val := by
  have len : ps.length = out.length := by rw [← same, List.length_map]
  apply List.ext_getElem (by simp [assign, len])
  intro i hi hj
  have bound : i < ps.length := by simpa [assign] using hi
  have good : i < out.length := by simpa using hj
  set p := ps[i]
  have h : ps[i]? = some p := List.getElem?_eq_getElem bound
  have he := rank f ok h
  rw [List.getElem?_eq_getElem good] at he
  have num : (((ps.map (W.pk z)).take i).filter
      (fun w ↦ decide (w = W.pk z p))).length = (ps.take i).count p := by
    have b : (fun w ↦ decide (w = W.pk z p)) = (fun w ↦ w == W.pk z p) := by
      funext w
      rw [Bool.eq_iff_iff, decide_eq_true_eq, beq_iff_eq]
    rw [b, ← List.map_take, ← List.countP_eq_length_filter, ← List.count_eq_countP,
      List.count_map_of_injective _ _ (W.pk z).injective]
  have mask : (fun a ↦ decide (Fields.get (publicCode W z f) a = W.pk z p)) ∘ Fin.val =
      (fun a : Fin n ↦ decide (f a = p)) := by
    funext a
    simp only [Function.comp_apply, publicCode, get_arr, (W.pk z).injective.eq_iff]
  simp only [assign, List.getElem_map, List.getElem_range, nth]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map, h, Option.map_some,
    Option.getD_some, num, List.filter_map, mask, he]

end

section
variable {A : Type} {enc : A ↪ Word} {t : A → Word} {pool : A → List ℕ}
    {ps : A → List Word} {i : A → ℕ}

theorem nth_time (ht : ComputableInPolyTime t enc encBits)
    (hp : ComputableInPolyTime pool enc (encList encUnary))
    (hs : ComputableInPolyTime ps enc (encList encBits)) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun a ↦ nth (t a) (pool a) (ps a) (i a)) enc encUnary := by
  have p := listGetDWithInput hs hi []
  have matched := filterWith ((ComputableInPolyTime.snd enc encBits).decide_eq'
    (p.comp (ComputableInPolyTime.fst enc encBits))) id' (listTakeWithInput hs hi)
  have hits := filterWith ((get_time (ht.comp (ComputableInPolyTime.fst enc encUnary))
    (ComputableInPolyTime.snd enc encUnary)).decide_eq' (p.comp (ComputableInPolyTime.fst enc encUnary))) id' hp
  exact listGetDWithInput hits (length_list' matched) 0

theorem assign_time (ht : ComputableInPolyTime t enc encBits)
    (hp : ComputableInPolyTime pool enc (encList encUnary))
    (hs : ComputableInPolyTime ps enc (encList encBits)) :
    ComputableInPolyTime (fun a ↦ assign (t a) (pool a) (ps a)) enc (encList encUnary) := by
  have b := ComputableInPolyTime.fst enc encUnary
  exact mapWith (nth_time (ht.comp b) (hp.comp b) (hs.comp b) (ComputableInPolyTime.snd enc encUnary))
    id' (unary_range' (length_list' hs))

end

#print axioms assign_value
#print axioms assign_time

end Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment
