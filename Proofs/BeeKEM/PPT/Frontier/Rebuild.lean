module

public import Proofs.BeeKEM.PPT.Frontier.Parent
public import Proofs.BeeKEM.PPT.Frontier.Layer

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {A : Type} {enc : A ↪ Word}
    {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {c : Local} {box : Seal}

def makePath (c : Local) (box : Seal) (z : Nat) (root rows peers fill : Word)
    (cut : Nat) : Word :=
  tab (len rows) fun j ↦
    let parent := parentPair root rows j
    makeLayer c box z peers (get rows j) (left parent)
      (if j < cut then fill else right parent) (decide (cut ≤ j))

theorem makePath_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {N H : Nat}
    (root : Batch.Pair (P z)) (v : Fin H → Batch.Pool.Local (P z) N)
    (ps : Fin N → (P z).PK) (x : (P z).SK) (cut : Nat) :
    makePath p.program b.encrypt z (pairCode S W z root) (layersCode p z v)
      (publicCode W z ps) (message S z x) cut =
      pathCode W z (Batch.Path.frames x root (Batch.Pool.place x ps v) cut) := by
  have size : len (layersCode p z v) = H := len_arr _
  rw [makePath, size, pathCode]
  apply tab_eq
  intro i
  have row : get (layersCode p z v) i.val = rowCode p z (v i) := get_arr _ i
  rw [row, parentPair_value p z root v ps x i]
  simp only [pairCode, left_pair, right_pair, Batch.Path.frames]
  by_cases below : i.val < cut
  · simp only [ite_eq_left below, decide_eq_false (Nat.not_le_of_lt below)]
    exact makeLayer_value p b z ps (v i) _ x x false
  · simp only [ite_eq_right below, decide_eq_true (Nat.le_of_not_lt below)]
    exact makeLayer_value p b z ps (v i) _ _ x true

@[fun_prop] theorem makePath_time {z cut : A → Nat} {root rows peers fill : A → Word}
    (time : LocalTime c) (fast : SealTime box) (hz : ComputableInPolyTime z enc encUnary)
    (hroot : ComputableInPolyTime root enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hpeers : ComputableInPolyTime peers enc encBits)
    (hfill : ComputableInPolyTime fill enc encBits) (hcut : ComputableInPolyTime cut enc encUnary) :
    ComputableInPolyTime
      (fun a ↦ makePath c box (z a) (root a) (rows a) (peers a) (fill a) (cut a)) enc encBits := by
  unfold makePath
  refine tab_time (len_time hrows) ?_
  have base := ComputableInPolyTime.fst enc encUnary
  have j := ComputableInPolyTime.snd enc encUnary
  have parent := parentPair_time (hroot.comp base) (hrows.comp base) j
  have msg := (unary_lt' j (hcut.comp base)).ite_decide (hfill.comp base) (right_time parent)
  exact makeLayer_time time fast (hz.comp base) (hpeers.comp base) (get_time (hrows.comp base) j)
    (left_time parent) msg (unary_le' (hcut.comp base) j)

def rebuild (c : Local) (box : Seal) (z : Nat) (root rows peers fill : Word)
    (j : Nat) (focus packed : Word) : Word :=
  let row := get rows j
  let fresh := pair (pair focus (right (left row))) (right row)
  let updated := changeRow rows j fresh
  changeRow (makePath c box z root updated peers fill j) j packed

theorem rebuild_value (p : Inputs S W m q r) (b : Boxes p) (z : Nat) {N H : Nat}
    (root : Batch.Pair (P z)) (v : Fin H → Batch.Pool.Local (P z) N)
    (ps : Fin N → (P z).PK) (x : (P z).SK) (i : Fin H) (pk : (P z).PK) (ver : Version (P z)) :
    rebuild p.program b.encrypt z (pairCode S W z root) (layersCode p z v)
      (publicCode W z ps) (message S z x) i.val (W.pk z pk) (versionCode W z ver) =
      let blocks := Batch.Pool.place x ps v
      pathCode W z (Function.update (Batch.Path.frames x root
        (Function.update blocks i (Batch.Path.disclose (P := P z) (blocks i) pk)) i.val) i ver) := by
  let fresh : Batch.Pool.Local (P z) N := ((pk, (v i).1.2), (v i).2)
  have row : get (layersCode p z v) i.val = rowCode p z (v i) := get_arr _ i
  have code : pair (pair (W.pk z pk) (right (left (rowCode p z (v i)))))
      (right (rowCode p z (v i))) = rowCode p z fresh := by
    simp only [rowCode, pairCode, left_pair, right_pair, fresh]
  have place : Batch.Pool.place x ps (Function.update v i fresh) =
      Function.update (Batch.Pool.place x ps v) i
        (Batch.Path.disclose (P := P z) (Batch.Pool.place x ps v i) pk) := by
    funext j
    by_cases eq : j = i
    · subst j
      rw [Function.update_self]
      simp only [Batch.Pool.place, Function.update_self, Batch.Path.disclose, fresh]
    · rw [Function.update_of_ne eq]
      simp only [Batch.Pool.place, Function.update_of_ne eq]
  dsimp only [rebuild]
  rw [row, code, changeRow_value, makePath_value, place]
  exact changeRow_arr (versionCode W z) _ i ver

@[fun_prop] theorem rebuild_time {z j : A → Nat} {root rows peers fill focus packed : A → Word}
    (time : LocalTime c) (fast : SealTime box) (hz : ComputableInPolyTime z enc encUnary)
    (hroot : ComputableInPolyTime root enc encBits) (hrows : ComputableInPolyTime rows enc encBits)
    (hpeers : ComputableInPolyTime peers enc encBits) (hfill : ComputableInPolyTime fill enc encBits)
    (hj : ComputableInPolyTime j enc encUnary) (hfocus : ComputableInPolyTime focus enc encBits)
    (hpacked : ComputableInPolyTime packed enc encBits) :
    ComputableInPolyTime
      (fun a ↦ rebuild c box (z a) (root a) (rows a) (peers a) (fill a) (j a) (focus a) (packed a))
      enc encBits := by
  have row := get_time hrows hj
  have fresh := pair_time (pair_time hfocus (right_time (left_time row))) (right_time row)
  have updated := changeRow_time hrows hj fresh
  have path := makePath_time time fast hz hroot updated hpeers hfill hj
  exact changeRow_time path hj hpacked

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
