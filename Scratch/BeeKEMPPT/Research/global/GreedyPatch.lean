import Scratch.BeeKEMPPT.Research.global.GreedyLayers

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

def aligned (h d j : ℕ) (f p : Word) :=
  if j+(h-d) < h then Fields.get f (j+(h-d)) else p

def version (h d j : ℕ) (table f p ct : Word) (L : List ℕ) :=
  let boxes := L.map (fun k ↦ Fields.pair (Fields.get table k) (Fields.get ct k))
  Fields.pair (aligned h d (j+1) f p) (Fields.pair (aligned h d j f p) (encList encBits boxes))

def patch (m q h i u : ℕ) (pairs t f p ct : Word) :=
  let d := treeDepth t
  let table := poolPublic pairs
  let L := row m q h i u table t
  let vs := (List.range d).map (fun j ↦ version h d j table f p ct (L j))
  Fields.pair (aligned h d 0 f p) (encList encBits vs.reverse)

section
variable {P : ℕ → Suite} {bits : ℕ → ℕ} (S : Setup P bits) (W : Wire P) (z : ℕ)
    {m q h n d : ℕ} (f : Fin h → (P z).PK) (p : (P z).PK)

theorem aligned_value (d j : ℕ) :
    aligned h d j (publicCode W z f) (W.pk z p) = W.pk z (field f p d j) := by
  by_cases good : j+(h-d) < h
  · rw [aligned, field, ite_eq_left good, dite_eq_left good, publicCode, get_arr_of_lt _ good]
  · rw [aligned, field, ite_eq_right good, dite_eq_right good]

theorem version_value (d j : ℕ) (r : Pairs (P z) n) (C : Fin n → (P z).CT) (L : List (Fin n)) :
    version h d j (publicCode W z (pubs r)) (publicCode W z f) (W.pk z p) (cipherCode W z C)
      (L.map Fin.val) = versionCode W z (publicLayer r f p C d j L) := by
  simp only [version, aligned_value, versionCode, publicLayer, List.map_map]
  simp only [publicCode, cipherCode, Function.comp_def, get_arr]

variable (i : Wide.Slot q) (u : User m) (t : Tree (User m) (P z))
    (r : Pairs (P z) (Wide.count m q h))

theorem patch_value (C : Index m q h → (P z).CT)
    (depth : t.depth ≤ h) (ok : Record.Original.Covered i r u t) :
    patch m q h i.val u.val (arr (fun a ↦ pairCode S W z (r a))) (treeCode W z t)
      (publicCode W z f) (W.pk z p) (cipherCode W z C) =
    patchCode W z (Record.Original.rebuild r f p C t.depth (batch i r u t depth)) := by
  simp only [patch, treeDepth_value, poolPublic_value, aligned_value, patchCode,
    Record.Original.rebuild, List.map_reverse, List.map_ofFn]
  apply congrArg (Fields.pair _)
  apply congrArg (encList encBits)
  apply congrArg List.reverse
  apply (encList encBits).injective
  apply tab_eq
  intro j
  rw [row_value i W z u t r ok depth j]
  exact version_value W z f p _ _ _ _ _

end

section
variable {A : Type} {enc : A ↪ Word} {m q h i u d j : A → ℕ}
    {t pairs table f p ct : A → Word} {L : A → List ℕ}

theorem aligned_time (hh : ComputableInPolyTime h enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hf : ComputableInPolyTime f enc encBits) (hp : ComputableInPolyTime p enc encBits) :
    ComputableInPolyTime (fun a ↦ aligned (h a) (d a) (j a) (f a) (p a)) enc encBits := by
  have atJ := unary_add' hj (unary_sub' hh hd)
  exact (unary_lt' atJ hh).ite_decide (get_time hf atJ) hp

theorem version_time (hh : ComputableInPolyTime h enc encUnary)
    (hd : ComputableInPolyTime d enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hb : ComputableInPolyTime table enc encBits)
    (hf : ComputableInPolyTime f enc encBits) (hp : ComputableInPolyTime p enc encBits)
    (hc : ComputableInPolyTime ct enc encBits) (hl : ComputableInPolyTime L enc (encList encUnary)) :
    ComputableInPolyTime (fun a ↦ version (h a) (d a) (j a) (table a) (f a) (p a) (ct a) (L a))
      enc encBits := by
  have b := ComputableInPolyTime.fst enc encUnary
  have k := ComputableInPolyTime.snd enc encUnary
  have cells := mapWith (pair_time (get_time (hb.comp b) k) (get_time (hc.comp b) k)) id' hl
  exact pair_time (aligned_time hh hd (unary_add' hj (.const 1)) hf hp)
    (pair_time (aligned_time hh hd hj hf hp) (cells.of_enc_eq fun _ ↦ rfl))

theorem patch_time (hm : ComputableInPolyTime m enc encUnary)
    (hq : ComputableInPolyTime q enc encUnary) (hh : ComputableInPolyTime h enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hr : ComputableInPolyTime pairs enc encBits) (ht : ComputableInPolyTime t enc encBits)
    (hf : ComputableInPolyTime f enc encBits) (hp : ComputableInPolyTime p enc encBits)
    (hc : ComputableInPolyTime ct enc encBits) :
    ComputableInPolyTime (fun a ↦ patch (m a) (q a) (h a) (i a) (u a) (pairs a) (t a)
      (f a) (p a) (ct a)) enc encBits := by
  have d := treeDepth_time ht
  have b := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have tab := (poolPublic_time hr).comp b
  have L := row_time (hm.comp b) (hq.comp b) (hh.comp b) (hi.comp b) (hu.comp b) (ht.comp b) tab j
  have v := version_time (hh.comp b) (d.comp b) j tab (hf.comp b) (hp.comp b) (hc.comp b) L
  have vs := (listReverse encBits).comp (mapWith v id' (unary_range' d))
  exact pair_time (aligned_time hh d (.const 0) hf hp) (vs.of_enc_eq fun _ ↦ rfl)

end

#print axioms patch_value
#print axioms patch_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.Assignment
