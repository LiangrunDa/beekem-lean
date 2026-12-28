import Scratch.BeeKEMPPT.Research.fresh_machine.DualInput
import Scratch.BeeKEMPPT.Research.global.TrialWatch
import Scratch.BeeKEMPPT.Research.global.TrialTurn

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)
open Record Record.Original
open TrialTape (join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

variable {τ : ℕ → Type}

structure Spec (S : Setup P bits) (W : Wire P) (T : Phase.Private.Tagged P bits m q τ r)
    (run : Input → Word) : Prop where
  before : ∀ (z k : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (Q : (P z).PK)
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z))),
    (∀ j, (S.K z).sk (x j).1 = (x j).2) →
    run (z,k,i.val,join S z a w,W.pk z Q,poolCode S W z x,
      publicCode W z (allKeys (oldTable x)),false,[],List.ofFn (S.pad z)) =
      maybeCode (senderCode W z)
        (Original.pre S z (Varying.positive q z) (localActor T z a) k i w Q x)
  after : ∀ (z k : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (Q : (P z).PK)
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z))),
    (∀ j, (S.K z).sk (x j).1 = (x j).2) →
    ∀ (R : Wide.Table (P z) (m z) (q z) (Varying.height q z))
      (msg : Patch (P z)) (y : Bits (bits z)),
    let I := boardAt S z (Varying.positive q z) i w x R (some msg)
    let V := localActor T z a (tags S z i w Q)
    run (z,k,i.val,join S z a w,W.pk z Q,poolCode S W z x,publicCode W z (allKeys R),
      true,patchCode W z msg,List.ofFn y) =
      [Wide.judge k (Original.finish I k i (Position.extend w.2 (S.pad z)) (S.pad z)
        (Original.reply S z i w x) x y false (none,∅) (V (.inl (.ready I.initial))))]

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual
