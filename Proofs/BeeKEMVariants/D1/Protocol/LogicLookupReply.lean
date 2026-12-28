module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicLookupWallet
public import Proofs.BeeKEMVariants.D1.Protocol.LogicLookupSession
public import Proofs.BeeKEMVariants.D1.Protocol.LogicTrace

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

def reply (M n t k : Nat) (ideals lane xs : Word) (now : Nat)
    (w req d patches batch : Word) :=
  answer w req d patches batch (wallet M k lane xs now w d)
    (read M n t ideals lane xs now d)

@[fun_prop] theorem reply_time {m : A → Nat} {n : A → Nat} {t : A → Nat} {k : A → Nat} {ideals : A → Word} {lane : A → Word} {xs : A → Word} {now : A → Nat} {w : A → Word} {req : A → Word} {d : A → Word} {patches : A → Word} {batch : A → Word}
    (hm : ComputableInPolyTime m enc encUnary)
    (hn : ComputableInPolyTime n enc encUnary)
    (ht : ComputableInPolyTime t enc encUnary)
    (hk : ComputableInPolyTime k enc encUnary)
    (hideals : ComputableInPolyTime ideals enc encBits)
    (hlane : ComputableInPolyTime lane enc encBits)
    (hxs : ComputableInPolyTime xs enc encBits)
    (hnow : ComputableInPolyTime now enc encUnary)
    (hw : ComputableInPolyTime w enc encBits)
    (hreq : ComputableInPolyTime req enc encBits)
    (hd : ComputableInPolyTime d enc encBits)
    (hpatches : ComputableInPolyTime patches enc encBits)
    (hbatch : ComputableInPolyTime batch enc encBits) :
    ComputableInPolyTime (fun z ↦ reply (m z) (n z) (t z) (k z) (ideals z) (lane z) (xs z) (now z) (w z) (req z) (d z) (patches z) (batch z)) enc encBits := by
  exact answer_time hw hreq hd hpatches hbatch (wallet_time hm hk hlane hxs hnow hw hd)
    (read_time hm hn ht hideals hlane hxs hnow hd)

variable (S : Setup P bits) (W : PPT.Wire P) (z : Nat)
    (tr : D1Port.World P bits z Q (M+1) A) (ideals : Word)
    (ideal : ∀ i, tr.ideal i = KeyLaw.readBits (bits z) (Product.part (bits z) i.val ideals))
    (q : Fin Q)

include ideal

theorem reply_value :
    reply (M+1) (bits z) tr.t tr.k ideals (D1Exec.laneCode S W z tr.lane)
      (table (tr.idx q).sent) q.val (code Q (tr.idx q).state.owner (tr.idx q).state.hist)
      (command requestCode (tr.cmd q)).2.2 (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q)))
      (patches W z (tr.app q).data) (D1Port.patchCode W z (tr.patch q)) =
      D1Port.replyCode S W z (D1Port.responseAt tr q
        (Stage.selectWord (tr.idx q) q (tr.cmd q) (tr.deposited q)).1) := by
  rw [reply, wallet_value S W z tr q, read_value S W z tr ideals ideal q]
  exact answer_value S W (tr.app q).data (sized_idx tr q).2.le (tr.cmd q) (tr.patch q)
    (Stage.contents tr.k (tr.idx q) q (tr.cmd q) (tr.keys q))
    (Stage.selectWord (tr.idx q) q (tr.cmd q) (tr.deposited q)).1

theorem reply_length {l : Nat} (budget : D1Port.Budget S W z l tr) :
    (reply (M+1) (bits z) tr.t tr.k ideals (D1Exec.laneCode S W z tr.lane)
      (table (tr.idx q).sent) q.val (code Q (tr.idx q).state.owner (tr.idx q).state.hist)
      (command requestCode (tr.cmd q)).2.2 (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q)))
      (patches W z (tr.app q).data) (D1Port.patchCode W z (tr.patch q))).length ≤
      D1Port.replyCap l := by
  rw [reply_value S W z tr ideals ideal q]
  exact budget.response q _

end Proofs.BeeKEM.Variants.C1.D1Logic.Lookup
