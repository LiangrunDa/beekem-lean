import Scratch.BeeKEMPPT.Research.global.TrialWrap

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def ordinary (z i u : ℕ) (ω pairs table t : Word) :=
  let layers := (List.range (treeDepth t)).map (fun j ↦ wrapped p z i j u ω pairs table t)
  Fields.pair (left (keyAt p z ω pairs i 0)) (encList encBits layers.reverse)

def update (z i op u : ℕ) (ω pairs table t : Word) (post : Bool) (msg : Word) :=
  let j := rowSlot (q z) op
  if j = i ∧ post = true then msg else ordinary p z j u ω pairs table t

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z))
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (T : Wide.Table (P z) (m z) (q z) (Varying.height q z))
    (valid : ∀ k, (S.K z).sk (x k).1 = (x k).2)

theorem height (g : Public.Group (User (m z)) (P z)) (u : User (m z))
    (bound : g.rank < q z + 2) : (g.tree u).depth ≤ Varying.height q z := by
  have sub : g.inbox u ⊆ Finset.range g.rank :=
    fun _ member ↦ Finset.mem_range.mpr (lt_nextId (g.sub u member))
  have size : addCountOn g.net (g.inbox u) ≤ g.rank :=
    (Finset.card_filter_le _ _).trans ((Finset.card_le_card sub).trans_eq (Finset.card_range _))
  refine (depth_materialize ..).trans ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr ?_)
  rw [Varying.height, pow_succ]
  have power := Nat.le_pow_clog (by decide : 1 < 2) (q z+2)
  omega

include valid

theorem ordinary_value (u : User (m z)) (t : Tree (User (m z)) (P z)) (pf : t.Perfect)
    (depth : t.depth ≤ Varying.height q z) :
    let τ := localTape S z (Varying.positive q z) w x T i
    ordinary p z i.val u.val (join S z a w) (poolCode S W z x) (publicCode W z (allKeys T))
      (treeCode W z t) =
    patchCode W z (Record.Original.direct (localKeys S z w x i) τ.dummy τ.coins u t) := by
  intro τ
  have priv : ∀ j, (localKeys S z w x i j).2 = (S.K z).sk (τ.key j) := by
    intro j
    change (localKeys S z w x i j).2 = (S.K z).sk (localKeys S z w x i j).1
    rw [localKeys]
    split
    · exact (valid _).symm
    · exact (S.pointwise z _).symm
  rw [Record.Original.direct_eq _ (S.K z) τ u t (fun _ ↦ rfl) priv]
  simp only [ordinary, treeDepth_value, keyAt_value, pairCode, left_pair, patchCode, Tree.plan_personal]
  apply congrArg (Fields.pair _)
  apply congrArg (encList encBits)
  apply List.reverse_inj.mp
  rw [List.reverse_reverse, ← List.map_reverse]
  apply List.ext_getElem?
  intro j
  by_cases small : j < t.depth
  · rw [List.getElem?_map, List.getElem?_range small, List.getElem?_map,
      plan_layer pf _ _ _ small, Option.map_some, Option.map_some,
      wrapped_value p z a w i j x T u t (small.trans_le depth)]
    rw [← priv, ← priv]
    rfl
  · rw [List.getElem?_eq_none (by simp; omega),
      List.getElem?_eq_none (by simp [Tree.plan_length pf]; omega)]

theorem update_value (g : Public.Group (User (m z)) (P z)) (u : User (m z))
    (bound : g.rank < q z + 2) (msg : Option (Patch (P z))) :
    update p z i.val g.rank u.val (join S z a w) (poolCode S W z x)
      (publicCode W z (allKeys T)) (treeCode W z (g.tree u)) msg.isSome
      ((msg.map (patchCode W z)).getD []) =
    patchCode W z ((boardAt S z (Varying.positive q z) i w x T msg).patch u g.rank (g.tree u)) := by
  simp only [update, rowSlot_value, Fin.val_inj, boardAt,
    ordinary_value p z a w _ x T valid u (g.tree u) (materialize_fits _ _).perfect (height z g u bound)]
  cases msg <;> by_cases hit : Repeated.slot (q z) g.rank = i <;> simp [hit]

end

section
variable {A : Type} {enc : A ↪ Word} {z i op u : A → ℕ} {ω table pairs t msg : A → Word}
    {post : A → Bool}

theorem ordinary_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (hb : ComputableInPolyTime table enc encBits) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ ordinary p (z a) (i a) (u a) (ω a) (pairs a) (table a) (t a))
      enc encBits := by
  have b := ComputableInPolyTime.fst enc encUnary
  have layer := wrapped_time p (hz.comp b) (hi.comp b) (ComputableInPolyTime.snd enc encUnary)
    (hu.comp b) (hw.comp b) (hr.comp b) (hb.comp b) (ht.comp b)
  have layers := (listReverse encBits).comp (mapWith layer id' (unary_range' (treeDepth_time ht)))
  exact pair_time (left_time (keyAt_time p hz hw hr hi (.const 0))) (layers.of_enc_eq fun _ ↦ rfl)

theorem update_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (ho : ComputableInPolyTime op enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (hw : ComputableInPolyTime ω enc encBits)
    (hr : ComputableInPolyTime pairs enc encBits) (hb : ComputableInPolyTime table enc encBits)
    (ht : ComputableInPolyTime t enc encBits) (hf : ComputableInPolyTime post enc encBool)
    (hm : ComputableInPolyTime msg enc encBits) :
    ComputableInPolyTime (fun a ↦ update p (z a) (i a) (op a) (u a) (ω a) (pairs a)
      (table a) (t a) (post a) (msg a)) enc encBits := by
  have j := rowSlot_time (p.size.queries.comp hz) ho
  have use := decide_and (j.decide_eq' hi) (hf.decide_eq' (.const true))
  exact use.ite_decide hm (ordinary_time p hz j hu hw hr hb ht)

end
#print axioms update_value
#print axioms update_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
