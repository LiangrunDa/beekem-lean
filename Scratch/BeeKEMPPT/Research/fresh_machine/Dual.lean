import Scratch.BeeKEMPPT.Research.fresh_machine.DualTime
import Scratch.BeeKEMPPT.Research.fresh_machine.DualSpec
import Scratch.BeeKEMPPT.Research.global.TrialStable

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

open Select.Lottery.AddressSampler (rank)

variable {τ : ℕ → Type} {T : Phase.Private.Tagged P bits m q τ r}

section
variable (z k : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z)) (Q : (P z).PK)
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (R : Wide.Table (P z) (m z) (q z) (Varying.height q z)) (msg : Option (Patch (P z)))
    (y : Bits (bits z))
    (valid : ∀ j, (S.K z).sk (x j).1 = (x j).2)

def scene : Loop.Scene (P z) (m z) (q z) (bits z) where
  I := boardAt S z (Varying.positive q z) i w x R msg
  k := k
  i := i
  t := Position.extend w.2 (S.pad z)
  pad := S.pad z
  out := Original.reply S z i w x
  N := _
  pairs := x
  post := msg.isSome
  y := y

def packet (W : Wire P) : Input :=
  (z,k,i.val,join S z a w,W.pk z Q,poolCode S W z x,publicCode W z (allKeys R),msg.isSome,
    (msg.map (patchCode W z)).getD [],List.ofFn (if msg.isSome then y else S.pad z))

include valid in
theorem align :
    Loop.Matches S W z (scene z k w i x R msg y) (bundle p) (packet z k a w i Q x R msg y W)
      (Stable p z (join S z a w) (poolCode S W z x) (publicCode W z (allKeys R))
        ((msg.map (patchCode W z)).getD [])) where
  members := rfl
  queries := rfl
  window := rfl
  phase := rfl
  initial := stable_start p z _ _ _ _
  step s live room req := stable_step p z a w i x R msg valid k s req live room
  size s live le := stable_size p z _ _ _ _ s live le
  watch s _ room req := watch_value W z i s req room.le
  play s _ room req passed :=
    play_value p z a w i x R msg valid k (if msg.isSome then y else S.pad z) passed s req room

theorem init :
    (bundle p).boot (packet z k a w i Q x R msg y W) =
      (channel S W m).initial z (Fields.toss (r := r) (z := z) (rank (r z) a))
        (publicCode W z (tags S z i w Q)) (.inl (.ready (scene z k w i x R msg y).I.initial)) := by
  dsimp only [bundle,packet,scene]
  rw [client_value,labels_value,initial_value S W z (Varying.positive q z) i w x R msg,
    Fields.toss,Equiv.symm_apply_apply]
  rfl

include valid in
theorem full {A : Driver} {bound : ℕ → ℕ} (J : (bundle p).Budget encoding bound)
    {e : τ z → Word}
    (acts : Acts A ((T z (rank (r z) a)).value (tags S z i w Q)).value
      requestCode ((channel S W m).initial z (Fields.toss (r := r) (z := z) (rank (r z) a))
        (publicCode W z (tags S z i w Q))) (responseCode S W z) e (q z+1) bound) :
    Loop.Code.run J A (packet z k a w i Q x R msg y W) =
      let H := scene z k w i x R msg y
      H.result (senderCode W z) (none,∅) [] false
        (localActor T z a (tags S z i w Q) (.inl (.ready H.I.initial))) := by
  simp only [localActor,Actor.select,Phase.Private.read_value,Phase.Private.fix_eq]
  exact (align p z k a w i Q x R msg y valid).run J acts (init p z k a w i Q x R msg y)

end

theorem judge_prior {M : ℕ} (k : ℕ) (v : Option (Transcript (User M))) :
    Wide.judge k (v.map (Loop.Scene.priorLog [])) = Wide.judge k v := by
  cases v <;> rfl

include p in
theorem works (ok : FlexClient (channel S W m) W T) :
    ∃ run : Input → Word, ComputableInPolyTime run encoding encBits ∧ Spec S W T run := by
  obtain ⟨A,bound,hA,hb,ha⟩ := ok
  obtain ⟨J⟩ := (fast p).budget hb
  refine ⟨Loop.Code.run J A,(fast p).run hA J,?_,?_⟩
  · intro z k a w i Q x valid
    obtain ⟨e,acts⟩ := ha z (rank (r z) a) (tags S z i w Q)
    exact full p z k a w i Q x (oldTable x) none (S.pad z) valid J (T := T) acts
  intro z k a w i Q x valid R msg y
  obtain ⟨e,acts⟩ := ha z (rank (r z) a) (tags S z i w Q)
  have t := full p z k a w i Q x R (some msg) y valid J (T := T) acts
  simp only [Loop.Scene.result,scene,Option.isSome_some,ite_true,judge_prior] at t
  exact t

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Dual
