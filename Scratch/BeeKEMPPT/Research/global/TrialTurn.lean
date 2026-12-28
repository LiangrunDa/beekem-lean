import Scratch.BeeKEMPPT.Research.global.TrialArchive

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

open TreeStack (size_unary)

def publish (z i u : ℕ) (ω pairs table : Word) (post : Bool) (msg g used : Word) :=
  let t := userTree treeBuilder g u
  if treeMember u t then
    let path := update p z i (eventId g) u ω pairs table t post msg
    submit (m z) (q z) g used u (updateMsg u path (treeDirect u t)) true
  else deniedOut (Fields.pair (present g) used)

def onGroup (z i : ℕ) (ω pairs table : Word) (post : Bool) (msg st : Word)
    (tag u : ℕ) (a b : Word) :=
  if hasEvent (left st) then
    let g := right (left st)
    let used := right st
    if tag = 1 then inviteOut treeBuilder (m z) (q z) (initial (m z) pairs) g used u a.length
    else if tag = 2 then removeOut treeBuilder (m z) (q z) g used u a.length
    else if tag = 3 then publish p z i u ω pairs table post msg g used
    else deliverOut treeBuilder (m z) (q z) g used u a b.length
  else deniedOut st

def play (z k i : ℕ) (ω pairs table : Word) (post : Bool)
    (msg y : Word) (passed : Bool) (st req : Word) :=
  let tag := (left req).length
  let u := (left (right req)).length
  let a := left (right (right req))
  let b := right (right (right req))
  let pki := initial (m z) pairs
  if tag = 0 then (passed,createOut (m z) (q z) pki st u a)
  else if tag = 5 then (passed,archive post pki (message S z (S.fill z)) pairs k st u)
  else if tag = 4 ∨ tag = 6 then
    readOut p z i (reqCost tag) u passed ω pairs y st a
  else (passed,onGroup p z i ω pairs table post msg st tag u a b)

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z))
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))
    (T : Wide.Table (P z) (m z) (q z) (Varying.height q z)) (msg : Option (Patch (P z)))
    (valid : ∀ k, (S.K z).sk (x k).1 = (x k).2)

include valid

theorem publish_value (k : ℕ) (g : Public.Group (User (m z)) (P z))
    (used : Finset (User (m z) × ℕ)) (u : User (m z)) (lt : g.rank < q z+2) :
    let I := boardAt S z (Varying.positive q z) i w x T msg
    publish p z i.val u.val (join S z a w) (poolCode S W z x) (publicCode W z (allKeys T))
      msg.isSome ((msg.map (patchCode W z)).getD []) (groupCode W z (q z) g) (usedCode (q z) used) =
    changeCode S W z (q z) used (I.process k (some g) (.update u)) := by
  intro I
  simp only [publish, userTree_value treeBuilder W z (q z) g lt.le, treeMember_value, eventId_value,
    update_value p z a w i x T valid g u lt msg, treeDirect_value, Public.Inputs.process]
  split
  · exact submit_value S W z (q z) g lt used u
      (.update u (I.patch u g.rank (g.tree u)) ((g.tree u).direct u)) true
  · rfl

set_option maxHeartbeats 650000 in
theorem play_value (k : ℕ) (y : Bits (bits z)) (passed : Bool)
    (s : Public.State (User (m z)) (P z)) (req : Request (User (m z)))
    (lt : Public.boundary s.1 < q z+2) :
    let I := boardAt S z (Varying.positive q z) i w x T msg
    play p z k i.val (join S z a w) (poolCode S W z x) (publicCode W z (allKeys T)) msg.isSome
      ((msg.map (patchCode W z)).getD []) (List.ofFn y) passed
      (stateCode W z (q z) s) (requestCode req) =
    print S W z (q z) (step I k i (Position.extend w.2 (S.pad z)) (S.pad z)
      (Record.Original.reply S z i w x) x msg.isSome y passed s req) := by
  intro I
  cases req <;> simp only [play, requestCode, left_pair, right_pair, size_unary,
    initial_value S W z (Varying.positive q z) i w x T msg]
  case compromise u =>
    exact archive_value S W z (Varying.positive q z) i w x T msg k y passed s u lt.le
  all_goals simp only [step, Record.Original.ready, Bool.not_true, Bool.and_false]
  case create u xs =>
    exact congrArg (Prod.mk passed) (createOut_value S W z (q z) I k s.2 u s.1 xs)
  case challenge u c =>
    exact readOut_value p z a w i x y passed s u c (.challenge u c) lt.le
  case reveal u c =>
    exact readOut_value p z a w i x y passed s u c (.reveal u c) lt.le
  all_goals
    rcases s with ⟨_|g,used⟩
    · rfl
    change g.rank < q z+2 at lt
    simp only [onGroup, size_unary, stateCode, left_pair, right_pair, hasEvent_code, Option.isSome_some,
      ite_true, initial_value S W z (Varying.positive q z) i w x T msg]
    rw [show right (maybeCode (groupCode W z (q z)) (some g)) = groupCode W z (q z) g from right_pair _ _]
  case add u v =>
    exact congrArg (Prod.mk passed) (inviteOut_value treeBuilder S W z (q z) I k g lt used u v)
  case remove u v =>
    exact congrArg (Prod.mk passed) (removeOut_value treeBuilder S W z (q z) I k g lt used u v)
  case update u =>
    exact congrArg (Prod.mk passed) (publish_value p z a w i x T msg valid k g used u lt)
  case deliver u c v =>
    exact congrArg (Prod.mk passed) (deliverOut_value treeBuilder W z (q z) g v S lt.le used u c)

end

section
variable {A : Type} {enc : A ↪ Word} {z k i tag u : A → ℕ} {post passed : A → Bool}
    {ω pairs table msg g used st req a b y : A → Word}
    (hz : ComputableInPolyTime z enc encUnary) (hi : ComputableInPolyTime i enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (ht : ComputableInPolyTime table enc encBits) (hf : ComputableInPolyTime post enc encBool)
    (hm : ComputableInPolyTime msg enc encBits)

include hz hi hw hr ht hf hm

theorem publish_time (hu : ComputableInPolyTime u enc encUnary)
    (hg : ComputableInPolyTime g enc encBits) (hs : ComputableInPolyTime used enc encBits) :
    ComputableInPolyTime (fun x ↦ publish p (z x) (i x) (u x) (ω x) (pairs x) (table x)
      (post x) (msg x) (g x) (used x)) enc encBits := by
  have tree := userTree_time treeBuilder hg hu
  have path := update_time p hz hi (eventId_time hg) hu hw hr ht tree hf hm
  have message := updateMsg_time hu path (treeDirect_time hu tree)
  have yes := submit_time (p.size.members.comp hz) (p.size.queries.comp hz) hg hs hu message (.const true)
  exact (treeMember_time hu tree).ite yes (deniedOut_time (pair_time (present_time hg) hs))

theorem onGroup_time (hs : ComputableInPolyTime st enc encBits)
    (htag : ComputableInPolyTime tag enc encUnary) (hu : ComputableInPolyTime u enc encUnary)
    (ha : ComputableInPolyTime a enc encBits) (hb : ComputableInPolyTime b enc encBits) :
    ComputableInPolyTime (fun x ↦ onGroup p (z x) (i x) (ω x) (pairs x) (table x)
      (post x) (msg x) (st x) (tag x) (u x) (a x) (b x)) enc encBits := by
  have g := right_time (left_time hs)
  have used := right_time hs
  have m := p.size.members.comp hz
  have q := p.size.queries.comp hz
  have invite := inviteOut_time treeBuilder m q (initial_time m hr) g used hu (length_bits.comp ha)
  have remove := removeOut_time treeBuilder m q g used hu (length_bits.comp ha)
  have rotate := publish_time p hz hi hw hr ht hf hm hu g used
  have deliver := deliverOut_time treeBuilder m q g used hu ha (length_bits.comp hb)
  have last := (htag.decide_eq' (.const 3)).ite_decide rotate deliver
  have next := (htag.decide_eq' (.const 2)).ite_decide remove last
  exact (hasEvent_time (left_time hs)).ite ((htag.decide_eq' (.const 1)).ite_decide invite next)
    (deniedOut_time hs)

theorem play_time (hk : ComputableInPolyTime k enc encUnary)
    (hy : ComputableInPolyTime y enc encBits) (hb : ComputableInPolyTime passed enc encBool)
    (hs : ComputableInPolyTime st enc encBits) (hq : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun x ↦ play p (z x) (k x) (i x) (ω x) (pairs x) (table x)
      (post x) (msg x) (y x) (passed x) (st x) (req x)) enc (encProd encBool encBits) := by
  have tag := length_bits.comp (left_time hq)
  have u := length_bits.comp (left_time (right_time hq))
  have a := left_time (right_time (right_time hq))
  have b := right_time (right_time (right_time hq))
  have m := p.size.members.comp hz
  have q := p.size.queries.comp hz
  have pki := initial_time m hr
  have create := hb.prod (createOut_time m q pki hs u a)
  have snap := hb.prod (archive_time hf pki ((pad_time p.size p.good).comp hz) hr hk hs u)
  have read := readOut_time p hz hi (reqCost_time tag) u hb hw hr hy hs a
  have more := hb.prod (onGroup_time p hz hi hw hr ht hf hm hs tag u a b)
  have test := decide_or (tag.decide_eq' (.const 4)) (tag.decide_eq' (.const 6))
  exact (tag.decide_eq' (.const 0)).ite_decide create
    ((tag.decide_eq' (.const 5)).ite_decide snap (test.ite_decide read more))

end

#print axioms play_value
#print axioms play_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
