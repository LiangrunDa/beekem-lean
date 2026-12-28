import Scratch.BeeKEMPPT.Research.global.TrialKeys

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def cell (z i j : ℕ) (ω table lo hi pk : Word) :=
  let pos := layerRecipient (m z) (q z) (Varying.height q z) i table pk
  let randomness := (slips S m q r z ω i j pos).2.2.1.2
  let shared := p.program.share (z,pk,right lo)
  Fields.pair pk (p.program.encrypt (((z,right hi),shared),randomness))

def wrapped (z i j u : ℕ) (ω pairs table t : Word) :=
  let lo := keyAt p z ω pairs i j
  let hi := keyAt p z ω pairs i (j+1)
  let spare := Fields.get table (spareId (m z) (Varying.height q z) i j)
  let targets := targetList spare (treeSibling u j t)
  let cells := (Fields.list targets).map (cell p z i j ω table lo hi)
  Fields.pair (left hi) (Fields.pair (left lo) (encList encBits cells))

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (j : ℕ)
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (T : Wide.Table (P z) (m z) (q z) (Varying.height q z))

theorem cell_value (lo hi : (P z).PK × (P z).SK) (pk : (P z).PK) (lt : j < Varying.height q z) :
    cell p z i.val j (join S z a w) (publicCode W z (allKeys T)) (pairCode S W z lo)
      (pairCode S W z hi) (W.pk z pk) =
    Fields.pair (W.pk z pk) (W.ct z ((P z).enc ((P z).share pk lo.2) hi.2
      ((localTape S z (Varying.positive q z) w x T i).coins (j+1) pk))) := by
  simp only [cell, pairCode, right_pair, layerRecipient_value]
  rw [show slips S m q r z (join S z a w) i.val j (recipient i T pk).val =
      fields a w i ⟨j,lt⟩ (recipient i T pk) from slips_value z a w i ⟨j,lt⟩ _]
  simp only [fields, localTape, Nat.add_sub_cancel, dite_eq_left lt]
  rw [p.good.share z pk lo.2, p.good.encrypt z, Setup.enc, Equiv.symm_apply_apply]
  rfl

theorem wrapped_value (u : User (m z)) (t : Tree (User (m z)) (P z)) (lt : j < Varying.height q z) :
    let l := localKeys S z w x i j
    let b := localKeys S z w x i (j+1)
    let τ := localTape S z (Varying.positive q z) w x T i
    wrapped p z i.val j u.val (join S z a w) (poolCode S W z x) (publicCode W z (allKeys T))
      (treeCode W z t) =
    versionCode W z (Version.wrap l.1 l.2 b.1 b.2 (layerPeers t u τ j) (τ.coins (j+1))) := by
  have spare : Fields.get (publicCode W z (allKeys T))
      (spareId (m z) (Varying.height q z) i.val j) =
      W.pk z ((localTape S z (Varying.positive q z) w x T i).dummy (j+1)) := by
    rw [← spare_id (m z) i ⟨j,lt⟩, publicCode, get_arr, allKeys, Equiv.symm_apply_apply]
    simp only [localTape, Nat.add_sub_cancel, dummyAt, dite_eq_left lt]
  dsimp only
  simp only [wrapped, keyAt_value, spare, treeSibling_value, TreeStack.keys, targetList_value,
    TreeStack.bits_list, List.map_map, Version.wrap, versionCode, layerPeers]
  simp only [Function.comp_def, cell_value p z a w i j x T _ _ _ lt]
  simp only [pairCode, left_pair]

end

section
variable {A : Type} {enc : A ↪ Word} {z i j u : A → ℕ} {ω table lo high pk pairs t : A → Word}

theorem cell_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (ht : ComputableInPolyTime table enc encBits)
    (hl : ComputableInPolyTime lo enc encBits) (hb : ComputableInPolyTime high enc encBits)
    (hk : ComputableInPolyTime pk enc encBits) :
    ComputableInPolyTime (fun a ↦ cell p (z a) (i a) (j a) (ω a) (table a) (lo a) (high a) (pk a))
      enc encBits := by
  have pos := layerRecipient_time (p.size.members.comp hz) (p.size.queries.comp hz)
    (p.size.height.comp hz) hi ht hk
  have coin := (slips_time p hz hw hi hj pos).snd'.snd'.fst'.snd'
  have shared := p.good.time.share.comp (hz.prod (hk.prod (right_time hl)))
  exact pair_time hk (p.good.time.encrypt.comp (((hz.prod (right_time hb)).prod shared).prod coin))

theorem wrapped_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hj : ComputableInPolyTime j enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (hb : ComputableInPolyTime table enc encBits) (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ wrapped p (z a) (i a) (j a) (u a) (ω a) (pairs a) (table a) (t a))
      enc encBits := by
  have lo := keyAt_time p hz hw hr hi hj
  have up := keyAt_time p hz hw hr hi (unary_add' hj (.const 1))
  have spare := get_time hb (spareId_time (p.size.members.comp hz) (p.size.height.comp hz) hi hj)
  have peers := targetList_time spare (treeSibling_time hu hj ht)
  have b := ComputableInPolyTime.fst enc encBits
  have each := cell_time p (hz.comp b) (hi.comp b) (hj.comp b) (hw.comp b) (hb.comp b)
    (lo.comp b) (up.comp b) (ComputableInPolyTime.snd enc encBits)
  have cells := mapWith each id' ((Decoder.list Decoder.bits).computableInPolyTime.comp peers)
  exact pair_time (left_time up) (pair_time (left_time lo) (cells.of_enc_eq fun _ ↦ rfl))

end

#print axioms wrapped_value
#print axioms wrapped_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
