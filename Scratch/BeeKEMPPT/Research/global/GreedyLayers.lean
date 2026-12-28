import Scratch.BeeKEMPPT.Research.global.GreedyLists
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def poolPublic (pairs : Word) := tab (len pairs) fun a ↦ left (Fields.get pairs a)

def index (h d : ℕ) (L : ℕ → List ℕ) (x : ℕ) :=
  let hit := (List.range d).find? (fun j ↦ decide (x ∈ L j))
  if hit.isSome then hit.getD 0 + (h-d) else 0

def plan (m q h i u : ℕ) (pairs tree : Word) : List ℕ :=
  let table := poolPublic pairs
  (List.range (len pairs)).map (index h (treeDepth tree) (row m q h i u table tree))

section
variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (W : Wire P) (z : ℕ)
    {m q h n d : ℕ}

theorem poolPublic_value (r : Pairs (P z) n) :
    poolPublic (arr (fun i ↦ pairCode S W z (r i))) = publicCode W z (pubs r) := by
  rw [poolPublic, len_arr]
  apply tab_eq
  intro i
  rw [get_arr, pairCode, left_pair]
  rfl

theorem index_value {L : ℕ → List ℕ} {B : Fin d → List (Fin n)}
    (hh : 0 < h) (depth : d ≤ h) (ok : ∀ j : Fin d, L j.val = (B j).map Fin.val)
    (x : Fin n) :
    index h d L x.val = (chooseLayer hh depth B x).val := by
  have eq : (fun j ↦ decide (x.val ∈ L j)) ∘ Fin.val =
      (fun j : Fin d ↦ decide (x ∈ B j)) := by
    funext j
    rw [Function.comp_apply, ok j, Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq]
    simp only [List.mem_map, Fin.val_inj, exists_eq_right]
  rw [index, fin_range, List.find?_map, eq, chooseLayer]
  cases (List.finRange d).find? (fun j ↦ decide (x ∈ B j)) <;> rfl

variable (i : Wide.Slot q) (u : User m) (t : Tree (User m) (P z))
    (r : Pairs (P z) (Wide.count m q h))

theorem plan_value (hh : 0 < h) (depth : t.depth ≤ h) (ok : Record.Original.Covered i r u t) :
    plan m q h i.val u.val (arr (fun a ↦ pairCode S W z (r a))) (treeCode W z t) =
      List.ofFn (fun x ↦ (picks i r u t hh depth x).val) := by
  rw [plan, len_arr, poolPublic_value, treeDepth_value]
  apply List.ext_getElem (by simp)
  intro j _ hj
  simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
  exact index_value hh depth (row_value i W z u t r ok depth) ⟨j,by simpa using hj⟩

end

section
variable {A : Type} {enc : A ↪ Word} {m q h i u x d : A → ℕ} {t pairs : A → Word}

theorem poolPublic_time (hp : ComputableInPolyTime pairs enc encBits) :
    ComputableInPolyTime (fun a ↦ poolPublic (pairs a)) enc encBits := by
  refine tab_time (len_time hp) ?_
  exact left_time (get_time (hp.comp (ComputableInPolyTime.fst enc encUnary)) (ComputableInPolyTime.snd enc encUnary))

theorem index_time {L : A → ℕ → List ℕ} (hh : ComputableInPolyTime h enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary)
    (hl : ComputableInPolyTime (fun a : A × ℕ ↦ L a.1 a.2) (encProd enc encUnary) (encList encUnary))
    (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ index (h a) (d a) (L a) (x a)) enc encUnary := by
  have mem := ComputableInPolyTime.decide_mem hl (hx.comp (ComputableInPolyTime.fst enc encUnary))
  have hit := findWith mem id' (unary_range' hd)
  have off := unary_sub' hh hd
  exact (optionIsSome hit).ite (unary_add' (optionGetDWithInput hit (.const 0)) off) (.const 0)

theorem plan_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (ht : ComputableInPolyTime t enc encBits) (hp : ComputableInPolyTime pairs enc encBits) :
    ComputableInPolyTime (fun a ↦ plan (m a) (q a) (h a) (i a) (u a) (pairs a) (t a))
      enc (encList encUnary) := by
  have b := ComputableInPolyTime.fst enc encUnary
  have c := b.comp (ComputableInPolyTime.fst (encProd enc encUnary) encUnary)
  have layer := row_time (hm.comp c) (hq.comp c) (hh.comp c) (hi.comp c) (hu.comp c)
    (ht.comp c) ((poolPublic_time hp).comp c) (ComputableInPolyTime.snd (encProd enc encUnary) encUnary)
  exact mapWith (index_time (L:=fun a : A × ℕ ↦ row (m a.1) (q a.1) (h a.1) (i a.1)
    (u a.1) (poolPublic (pairs a.1)) (t a.1)) (hh.comp b) ((treeDepth_time ht).comp b)
    layer (ComputableInPolyTime.snd enc encUnary)) id' (unary_range' (len_time hp))

end

#print axioms plan_value
#print axioms plan_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment
