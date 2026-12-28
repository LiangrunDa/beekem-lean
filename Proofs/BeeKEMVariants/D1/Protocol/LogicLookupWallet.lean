module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicLookupRead

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic.Lookup

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open BeeKEMVariants.Dynamic

variable {A : Type} {enc : A ↪ Word} {M Q i j : Nat} {q : Fin Q} {f : Fin Q → Bool}

open IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits : Nat → Nat} {B z : Nat}

def walletItem (M : Nat) (lane xs : Word) (now j : Nat) :=
  let i := member M xs now j
  D1Exec.available (now*(M+1)+M) i true (material lane i)

theorem walletItem_value (S : Setup P bits) (W : PPT.Wire P) (z : Nat)
    (tr : Stage.Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (q : Fin Q) (j : Nat) :
    walletItem M (D1Exec.laneCode S W z tr.lane) (table (tr.idx q).sent) q.val j =
      D1Exec.optional (PPT.message S z) (tr.keys q (Stage.memberOf (tr.idx q) q j)) := by
  have slot : q.val*(M+1)+M = (Birth.session M q).val := by
    rw [Birth.session, Birth.slot_val]
    rfl
  have eq := D1Exec.available_eq (S := S) (W := W) tr.program tr.lane (Birth.session M q)
    (Stage.memberOf (tr.idx q) q j)
  simp only [tr.roles, Stage.memberOf, Birth.member_role, decide_true] at eq
  simp only [walletItem, slot, member_value, material_value]
  exact eq

@[fun_prop] theorem walletItem_time {m : A → Nat} {lane : A → Word} {xs : A → Word} {now : A → Nat} {j : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary)
    (hlane : ComputableInPolyTime lane enc encBits)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hj : ComputableInPolyTime j enc encUnary) :
    ComputableInPolyTime (fun z ↦ walletItem (m z) (lane z) (xs z) (now z) (j z)) enc encBits := by
  have hi := member_time hm hxs hnow hj
  exact D1Exec.available_time (by fun_prop) hi (.const true) (material_time hlane hi)

theorem rank_le {X Y Z : Type} (tr : Stage.Trace Q M X Y Z A) (q : Fin Q) :
    (tr.idx q).state.hist.rank ≤ q.val+1 := by
  rw [(tr.certified q).rank, Birth.issued]
  exact Nat.succ_le_succ ((List.length_filter_le _ _).trans (List.length_take_le _ _))

def wallet (M k : Nat) (lane xs : Word) (now : Nat) (w d : Word) :=
  D1Port.collect (exposeList w d k) (walletItem M lane xs now)

theorem wallet_value (S : Setup P bits) (W : PPT.Wire P) (z : Nat)
    (tr : Stage.Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (q : Fin Q) :
    wallet M tr.k (D1Exec.laneCode S W z tr.lane) (table (tr.idx q).sent) q.val
      (code Q (tr.idx q).state.owner (tr.idx q).state.hist)
      (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) =
      D1Port.heldCode S z (Stage.contents tr.k (tr.idx q) q (tr.cmd q) (tr.keys q)) := by
  have bound := (rank_le tr q).trans (show q.val+1 ≤ Q+2 by omega)
  rw [wallet, exposeList_value bound]
  exact D1Port.collect_eq S (z := z) tr.k (tr.idx q) q (tr.cmd q) (tr.keys q) _
    (fun j _ ↦ walletItem_value S W z tr q j)

@[fun_prop] theorem wallet_time {m : A → Nat} {k : A → Nat} {lane : A → Word} {xs : A → Word} {now : A → Nat} {w : A → Word} {d : A → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hlane : ComputableInPolyTime lane enc encBits)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hd : ComputableInPolyTime d enc encBits) :
    ComputableInPolyTime (fun z ↦ wallet (m z) (k z) (lane z) (xs z) (now z) (w z) (d z)) enc encBits := by
  have base := ComputableInPolyTime.fst enc encUnary
  exact D1Port.collect_time (exposeList_time hw hd hk)
    (walletItem_time (hm.comp base) (hlane.comp base) (hxs.comp base)
      (hnow.comp base) (ComputableInPolyTime.snd enc encUnary))

theorem count_le {X Y Z : Type} (tr : Stage.Trace Q M X Y Z A) (q : Fin Q) :
    (Stage.exposeList tr.k (tr.idx q) (tr.cmd q)).length ≤ min tr.k q.val := by
  rw [Stage.exposeList]
  split
  · rename_i x _
    rw [D1Recovery.ids, Retention.keep, List.length_take, Finset.length_sort]
    have sub : rows (tr.idx q).state.hist.event ((tr.idx q).state.hist.inbox x) x ⊆
        (tr.idx q).state.hist.seen :=
      Finset.Subset.trans (Finset.filter_subset _ _) ((tr.idx q).state.hist.sub x)
    have h := rank_le tr q
    rw [(tr.certified q).valid.reachable.rank_eq] at h
    exact min_le_min le_rfl ((Finset.card_le_card sub).trans (Nat.le_of_succ_le_succ h))
  exact Nat.zero_le _

theorem wallet_length (S : Setup P bits) (W : PPT.Wire P) (z : Nat)
    (tr : Stage.Trace Q M (P z).PK (P z).SK (Bits (bits z)) A) (q : Fin Q) :
    (wallet M tr.k (D1Exec.laneCode S W z tr.lane) (table (tr.idx q).sent) q.val
      (code Q (tr.idx q).state.owner (tr.idx q).state.hist)
      (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q)))).length ≤
      listBudget (min tr.k q.val) (pairBudget q.val (bits z+3)) := by
  rw [wallet_value S W z tr q, D1Port.heldCode, Stage.contents, List.map_map]
  apply listBudget_le
  · rw [List.length_map]
    exact count_le tr q
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  have mem : i ∈ (tr.idx q).state.hist.seen := by
    unfold Stage.exposeList at hi
    split at hi
    · exact (tr.idx q).state.hist.sub _ (D1Recovery.id_row hi).1
    contradiction
  have h := ((tr.idx q).state.hist.before mem).trans_le (rank_le tr q)
  dsimp only [Function.comp_apply, D1Port.item]
  apply pairBudget_le
  · rw [unaryWord_length]
    exact Nat.le_of_lt_succ h
  cases tr.keys q (Stage.memberOf (tr.idx q) q i) <;>
    simp only [D1Exec.optional, D1Exec.on, D1Exec.off, PPT.message, List.length_ofFn,
      TreeStack.size_pair, List.length_cons, List.length_nil] <;> omega

end Proofs.BeeKEM.Variants.C1.D1Logic.Lookup
