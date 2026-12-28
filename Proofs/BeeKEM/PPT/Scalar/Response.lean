module

public import Proofs.BeeKEM.PPT.Scalar.Rebuild
public import Proofs.BeeKEM.PPT.Frontier.Turn
public import Proofs.BeeKEM.PPT.Frontier.TreeBuilder

@[expose] public section

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

section
variable {D : Suite} {M Q b : ℕ}

def sent (passed : Bool) (a : Public.Frame (User M) D)
    (v : Option (Bool × Phase.Answer (User M) D b)) : Bool × PublicAnswer D M b :=
  ((v.map Prod.fst).getD passed, ⟨a.state,v.map Prod.snd,a.op,a.seen,false⟩)

def step (I : Public.Inputs (User M) D) (k : ℕ) (i : Wide.Slot Q)
    (t : ℕ → Bits b) (pad : Bits b) (out : Public.Root (User M) D → Bits b)
    {N : ℕ} (x : Pairs D N) (post : Bool) (y : Bits b) (passed : Bool)
    (s : Public.State (User M) D) (req : Request (User M)) :=
  let a := I.plain k s req
  let use := if post && !Record.Original.ready I k x s req then none
    else Public.move i.val t pad y out passed req a
  sent passed a use

def print (S : Setup P bits) (W : Wire P) (z Q : ℕ)
    (v : Bool × PublicAnswer (P z) M (bits z)) := (v.1, resultCode S W z Q v.2)

end

def samples (S : Setup P bits) (m q r : ℕ → ℕ) (z : ℕ) (ω : Word) :=
  tab (q z+1) fun i ↦ (slips S m q r z ω i 0 0).2.2.2

def answer (z i op : ℕ) (ω pairs t : Word) :=
  let j := rowSlot (q z) op
  if j = i then message S z (S.fill z)
  else p.program.share (z,left (keyAt p z ω pairs j (treeDepth t)), (tagAt p z ω j).2)

def send (i cost op : ℕ) (passed : Bool) (pad y sample actual : Word) :=
  let e := op-1
  if e = i ∧ passed = false then
    if cost = 1 then (true,present (labelWord 7 y)) else (passed,absent)
  else
    let real := if e = i then pad else actual
    let v := if cost = 1 ∧ e < i then sample else real
    (passed,present (labelWord 7 v))

def report (z i cost op : ℕ) (passed : Bool) (ω pairs t y : Word) :=
  let pad := message S z (S.fill z)
  let sample := sampleAt (q z) pad (samples S m q r z ω) (op-1)
  send i cost op passed pad y sample (answer p z i op ω pairs t)

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z))
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))

theorem samples_value :
    samples S m q r z (join S z a w) = samplesCode w.2 := by
  apply tab_eq
  intro k
  rw [first_value z a w k]
  rfl

theorem answer_value (v : Public.Root (User (m z)) (P z)) :
    answer p z i.val v.op (join S z a w) (poolCode S W z x) (treeCode W z v.tree) =
      List.ofFn (Record.Original.reply S z i w x v) := by
  simp only [answer, rowSlot_value, Fin.val_inj, Record.Original.reply, treeDepth_value,
    keyAt_value, pairCode, left_pair, tagAt_value]
  split
  · rfl
  · exact p.good.share z _ _

theorem report_value (v : Public.Root (User (m z)) (P z)) (req : Request (User (m z)))
    (passed : Bool) (y : Bits (bits z)) (s : Public.State (User (m z)) (P z))
    (op : ℕ) (seen : View) :
    let a₀ : Public.Frame (User (m z)) (P z) := ⟨s,.inr (some v),op,seen,false⟩
    let b := Public.move i.val (Position.extend w.2 (S.pad z)) (S.pad z) y
      (Record.Original.reply S z i w x) passed req a₀
    report p z i.val req.cost v.op passed (join S z a w) (poolCode S W z x)
      (treeCode W z v.tree) (List.ofFn y) =
      ((b.map Prod.fst).getD passed, maybeCode (responseCode S W z) (b.map Prod.snd)) := by
  have pad : message S z (S.fill z) = List.ofFn (S.pad z) := rfl
  simp only [report, pad, samples_value, sampleAt_value, answer_value, send, Public.move,
    Public.omitRoot]
  split_ifs <;> rfl

end

section
variable {A : Type} {enc : A ↪ Word} {z i cost op : A → ℕ} {passed : A → Bool}
    {ω pairs t pad y sample actual : A → Word}

include p in
theorem samples_time (hz : ComputableInPolyTime z enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) :
    ComputableInPolyTime (fun a ↦ samples S m q r (z a) (ω a)) enc encBits := by
  refine tab_time (unary_add' (p.size.queries.comp hz) (.const 1)) ?_
  have b := ComputableInPolyTime.fst enc encUnary
  exact (slips_time p (hz.comp b) (hw.comp b) (ComputableInPolyTime.snd enc encUnary)
    (.const 0) (.const 0)).snd'.snd'.snd'

theorem answer_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (ho : ComputableInPolyTime op enc encUnary)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (ht : ComputableInPolyTime t enc encBits) :
    ComputableInPolyTime (fun a ↦ answer p (z a) (i a) (op a) (ω a) (pairs a) (t a)) enc encBits := by
  have j := rowSlot_time (p.size.queries.comp hz) ho
  have lo := left_time (keyAt_time p hz hw hr j (treeDepth_time ht))
  have tag := (tagAt_time p hz hw j).snd'
  exact (j.decide_eq' hi).ite_decide ((pad_time p.size p.good).comp hz)
    (p.good.time.share.comp (hz.prod (lo.prod tag)))

theorem send_time (hi : ComputableInPolyTime i enc encUnary)
    (hc : ComputableInPolyTime cost enc encUnary) (ho : ComputableInPolyTime op enc encUnary)
    (hb : ComputableInPolyTime passed enc encBool)
    (hp : ComputableInPolyTime pad enc encBits) (hy : ComputableInPolyTime y enc encBits)
    (hs : ComputableInPolyTime sample enc encBits) (ha : ComputableInPolyTime actual enc encBits) :
    ComputableInPolyTime (fun a ↦ send (i a) (cost a) (op a) (passed a) (pad a) (y a)
      (sample a) (actual a)) enc (encProd encBool encBits) := by
  have e := unary_sub' ho (.const 1)
  have hit := e.decide_eq' hi
  have ask := hc.decide_eq' (.const 1)
  have cond := decide_and hit (hb.decide_eq' (.const false))
  have earlier := decide_and ask (unary_lt' e hi)
  have real := hit.ite_decide hp ha
  have v := earlier.ite_decide hs real
  have ans := hb.prod (present_time (labelWord_time (.const 7) v))
  have use := (ComputableInPolyTime.const (encIn:=enc) (encOut:=encBool) true).prod
    (present_time (labelWord_time (.const 7) hy))
  exact cond.ite_decide (ask.ite_decide use (hb.prod (.const absent))) ans

theorem report_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime cost enc encUnary)
    (ho : ComputableInPolyTime op enc encUnary) (hb : ComputableInPolyTime passed enc encBool)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (ht : ComputableInPolyTime t enc encBits) (hy : ComputableInPolyTime y enc encBits) :
    ComputableInPolyTime (fun a ↦ report p (z a) (i a) (cost a) (op a) (passed a)
      (ω a) (pairs a) (t a) (y a)) enc (encProd encBool encBits) := by
  have pad := (pad_time p.size p.good).comp hz
  have sample := sampleAt_time (p.size.queries.comp hz) pad (samples_time p hz hw) (unary_sub' ho (.const 1))
  exact send_time hi hc ho hb pad hy sample (answer_time p hz hi ho hw hr ht)

end
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def readOut (z i cost u : ℕ) (passed : Bool) (ω pairs y st ctr : Word) :=
  if hasEvent (left st) then
    let g := right (left st)
    let e := findEvent g u ctr
    let j := foundId e
    if hasEvent e && updateAt g j && !usedBefore (q z) (right st) u ctr then
      let v := report p z i cost j passed ω pairs (priorTree treeBuilder g j) y
      let next := noteUse (m z) (q z) (right st) u ctr
      (v.1,outcome (Fields.pair (left st) next) j (seenIds g) v.2)
    else (passed,missingRoot st j (seenIds g))
  else (passed,missingRoot st 0 (viewCode ∅))

section
variable (z : ℕ) (a : Bits (r z)) (w : Record.Original.Trial S z (m z) (q z) (Varying.height q z))
    (i : Wide.Slot (q z))
    (x : Pairs (P z) (Wide.count (m z) (q z) (Varying.height q z)))

theorem readOut_value (y : Bits (bits z)) (passed : Bool)
    (s : Public.State (User (m z)) (P z)) (u : User (m z)) (c : ℕ) (req : Request (User (m z)))
    (le : Public.boundary s.1 ≤ q z+2) :
    let ans := Public.fetch s u c
    let b := Public.move i.val (Position.extend w.2 (S.pad z)) (S.pad z) y
      (Record.Original.reply S z i w x) passed req ans
    readOut p z i.val req.cost u.val passed (join S z a w) (poolCode S W z x) (List.ofFn y)
      (stateCode W z (q z) s) (encNat c) =
      print S W z (q z) (sent passed ans b) := by
  rcases s with ⟨_|g,used⟩
  · by_cases mem : (u,c) ∈ used <;>
      simp only [readOut, stateCode, left_pair, hasEvent_code, Option.isSome_none,
        Bool.false_eq_true, ite_false, Public.fetch, Public.read, mem, ite_true] <;> rfl
  change g.rank ≤ q z+2 at le
  have proj : right (maybeCode (groupCode W z (q z)) (some g)) = groupCode W z (q z) g := right_pair _ _
  dsimp only
  simp only [readOut, stateCode, left_pair, right_pair, hasEvent_code, Option.isSome_some,
    ite_true, proj, findEvent_value W z (q z) g u le, foundId_value, seenIds_value, Public.fetch,
    Public.read, Option.bind_some, Public.Group.root]
  rcases Option.eq_none_or_eq_some (g.index u c) with hit | ⟨j,hit⟩
  · by_cases mem : (u,c) ∈ used <;> simp only [hit, mem, ite_true, ite_false] <;> rfl
  · obtain ⟨seen,author,_⟩ := event_limits hit
    have bound := seen_bound (q z) g le j seen
    have index := index_bound le hit
    let root : Public.Root (User (m z)) (P z) :=
      ⟨u,j,g.net.materialize (g.net.dag.past j)⟩
    have yes := report_value p z a w i x root req passed y (some g,insert (u,c) used) j g.seen
    dsimp only [root] at yes
    simp only [hit, Option.isSome_some, Option.getD_some, updateAt_value W z (q z) g bound,
      usedBefore_value used u index, noteUse_value used u index, priorTree_value treeBuilder W z (q z) g bound,
      yes, Option.bind_some, seen, author, true_and]
    by_cases mem : (u,c) ∈ used <;> by_cases upd : g.net.isUpdate j = true <;>
      simp only [upd, mem, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, ite_true, ite_false] <;> rfl

end

section
variable {A : Type} {enc : A ↪ Word} {z i cost u : A → ℕ} {passed : A → Bool}
    {ω pairs y st ctr : A → Word}

theorem readOut_time (hz : ComputableInPolyTime z enc encUnary)
    (hi : ComputableInPolyTime i enc encUnary) (hc : ComputableInPolyTime cost enc encUnary)
    (hu : ComputableInPolyTime u enc encUnary) (hb : ComputableInPolyTime passed enc encBool)
    (hw : ComputableInPolyTime ω enc encBits) (hr : ComputableInPolyTime pairs enc encBits)
    (hy : ComputableInPolyTime y enc encBits) (hst : ComputableInPolyTime st enc encBits)
    (hct : ComputableInPolyTime ctr enc encBits) :
    ComputableInPolyTime (fun a ↦ readOut p (z a) (i a) (cost a) (u a) (passed a)
      (ω a) (pairs a) (y a) (st a) (ctr a)) enc (encProd encBool encBits) := by
  have s := left_time hst
  have g := right_time s
  have used := right_time hst
  have e := findEvent_time g hu hct
  have j := foundId_time e
  have seen := seenIds_time g
  have hq := p.size.queries.comp hz
  have hit := bool_and' (bool_and' (hasEvent_time e) (updateAt_time g j))
    (bool_not.comp (usedBefore_time hq used hu hct))
  have v := report_time p hz hi hc j hb hw hr (priorTree_time treeBuilder g j) hy
  have next := noteUse_time (p.size.members.comp hz) hq used hu hct
  have good := v.fst'.prod (outcome_time (pair_time s next) j seen v.snd')
  exact (hasEvent_time s).ite (hit.ite good (hb.prod (missingRoot_time hst j seen)))
    (hb.prod (missingRoot_time hst (.const 0) (.const _)))

end
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

def senderCode (W : Wire P) (z : ℕ) {M : ℕ} (v : Sender (P z) M) :=
  Fields.pair (unaryWord v.1.val) (treeCode W z v.2)

def watch (i : ℕ) (st req : Word) :=
  if (left req).length = 3 then
    if hasEvent (left st) then
      let g := right (left st)
      let u := (left (right req)).length
      let t := userTree treeBuilder g u
      if eventId g = i+1 ∧ treeMember u t = true then
        present (Fields.pair (unaryWord u) t)
      else absent
    else absent
  else absent

theorem watch_value (W : Wire P) (z : ℕ) {M Q : ℕ} (i : Wide.Slot Q)
    (s : Public.State (User M) (P z)) (req : Request (User M))
    (le : Public.boundary s.1 ≤ Q+2) :
    watch i.val (stateCode W z Q s) (requestCode req) =
      maybeCode (senderCode W z) (Record.Original.inspect i s req) := by
  rcases s with ⟨_|g,used⟩
  · cases req <;> rfl
  change g.rank ≤ Q+2 at le
  have proj : right (maybeCode (groupCode W z Q) (some g)) = groupCode W z Q g := right_pair _ _
  cases req with
  | update u =>
    simp only [watch, requestCode, left_pair, right_pair, TreeStack.size_unary,
      stateCode, hasEvent_code, Option.isSome_some, ite_true, proj, eventId_value,
      userTree_value treeBuilder W z Q g le, treeMember_value, Record.Original.inspect]
    split <;> rfl
  | _ => rfl

theorem watch_time {A : Type} {enc : A ↪ Word} {i : A → ℕ} {st req : A → Word}
    (hi : ComputableInPolyTime i enc encUnary) (hs : ComputableInPolyTime st enc encBits)
    (hr : ComputableInPolyTime req enc encBits) :
    ComputableInPolyTime (fun a ↦ watch (i a) (st a) (req a)) enc encBits := by
  have flag := hasEvent_time (left_time hs)
  have g := right_time (left_time hs)
  have u := length_bits.comp (left_time (right_time hr))
  have t := userTree_time treeBuilder g u
  have step := (eventId_time g).decide_eq' (unary_add' hi (.const 1))
  have good := decide_and step ((treeMember_time u t).decide_eq' (.const true))
  have tag := (length_bits.comp (left_time hr)).decide_eq' (.const 3)
  have old := present_time (pair_time (unaryWord_time u) t)
  exact tag.ite_decide (flag.ite (good.ite_decide old (.const absent)) (.const absent)) (.const absent)

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Record Record.Original
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open TrialTape (fetch fields fetch_time fetch_join join)
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    (p : Inputs S W m q r)

open Assignment (poolPublic poolPublic_value poolPublic_time)
open Select.Meter (approved_value release_value)

def initial (m : ℕ) (pairs : Word) :=
  tab (m+1) fun a ↦ Fields.get (poolPublic pairs) a

def archive (post : Bool) (pki fill pairs : Word) (k : ℕ) (st : Word) (x : ℕ) :=
  let s := left st
  let ps := archivedKeys pki k s x
  let snap := reportWord treeBuilder s x (openArchive fill pairs ps)
  outcome st 0 (inboxView s x)
    (proceed (!(post && !checkArchive pairs ps)) (labelWord 5 snap))

section
variable {M Q h : ℕ} (S : Setup P bits) (W : Wire P) (z : ℕ) (hh : 0 < h)
    (i : Wide.Slot Q) (w : Record.Original.Trial S z M Q h)
    (x : Pairs (P z) (Wide.count M Q h))
    (T : Wide.Table (P z) M Q h) (msg : Option (Patch (P z)))

theorem initial_value :
    initial M (poolCode S W z x) = publicCode W z (boardAt S z hh i w x T msg).initial := by
  rw [initial, old_value]
  apply tab_eq
  intro a
  rw [publicCode, ← init_id h Q a, get_arr, allKeys, Equiv.symm_apply_apply]
  rfl

theorem pool_book :
    poolCode S W z x = bookCode S W z (List.ofFn x) := by
  simp only [poolCode, arr, bookCode, List.map_ofFn, Function.comp_def]

theorem known_eq :
    Select.known (List.ofFn x) = fun y ↦ decide (y ∈ List.ofFn (pubs x)) := by
  funext y
  simp only [Select.known, List.map_ofFn]
  rfl

theorem lookup_eq (y : (P z).PK) :
    Select.lookup (S.fill z) (List.ofFn x) y =
      (Record.Original.lookup x y).getD (S.fill z) := by
  have eq : List.ofFn x = (List.finRange _).map x := by
    apply List.ext_getElem (by simp)
    intro _ _ _
    simp
  rw [Select.lookup, Record.Original.lookup, eq, List.find?_map, Option.map_map]
  rfl

theorem archive_value (k : ℕ) (y : Bits (bits z)) (passed : Bool)
    (s : Public.State (User M) (P z)) (u : User M) (le : Public.boundary s.1 ≤ Q+2) :
    let I := boardAt S z hh i w x T msg
    (passed,archive msg.isSome (publicCode W z I.initial) (message S z (S.fill z))
      (poolCode S W z x) k (stateCode W z Q s) u.val) =
      print S W z Q (step I k i (Position.extend w.2 (S.pad z)) (S.pad z)
        (Record.Original.reply S z i w x) x msg.isSome y passed s (.compromise u)) := by
  intro I
  have retained : I.retained s.1 k u = Select.Levels.Redact.publicKeys I.initial k s.1 u := by
    cases s.1 <;> rfl
  have held : (fun y ↦ (y, Select.lookup (S.fill z) (List.ofFn x) y)) =
      (fun y ↦ (y,(Record.Original.lookup x y).getD (S.fill z))) := by
    funext y
    rw [lookup_eq S z x y]
  simp only [archive, stateCode, left_pair, archivedKeys_value W z Q _ k s.1 u le,
    pool_book, openArchive_value, checkArchive_value, reportWord_value treeBuilder S W z Q _ _ _ le,
    inboxView_value, approved_value, release_value, known_eq, held, step, Record.Original.ready,
    retained]
  rw [← retained]
  generalize (msg.isSome && !(I.retained s.1 k u).all
    (fun y ↦ decide (y ∈ List.ofFn (pubs x)))) = check
  cases check <;> rfl

end

section
variable {A : Type} {enc : A ↪ Word} {m k x : A → ℕ} {post : A → Bool}
    {pairs pki fill st : A → Word}

theorem initial_time (hm : ComputableInPolyTime m enc encUnary) (hp : ComputableInPolyTime pairs enc encBits) :
    ComputableInPolyTime (fun a ↦ initial (m a) (pairs a)) enc encBits := by
  refine tab_time (unary_add' hm (.const 1)) ?_
  exact get_time ((poolPublic_time hp).comp (ComputableInPolyTime.fst enc encUnary))
    (ComputableInPolyTime.snd enc encUnary)

theorem archive_time (hp : ComputableInPolyTime post enc encBool)
    (hi : ComputableInPolyTime pki enc encBits) (hf : ComputableInPolyTime fill enc encBits)
    (hr : ComputableInPolyTime pairs enc encBits) (hk : ComputableInPolyTime k enc encUnary)
    (hs : ComputableInPolyTime st enc encBits) (hx : ComputableInPolyTime x enc encUnary) :
    ComputableInPolyTime (fun a ↦ archive (post a) (pki a) (fill a) (pairs a)
      (k a) (st a) (x a)) enc encBits := by
  have s := left_time hs
  have ps := archivedKeys_time hi hk s hx
  have snap := reportWord_time treeBuilder s hx (openArchive_time hf hr ps)
  have ok := bool_not.comp (bool_and' hp (bool_not.comp (checkArchive_time hr ps)))
  exact outcome_time hs (.const 0) (inboxView_time s hx) (proceed_time ok (labelWord_time (.const 5) snap))

end

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end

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

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun

end
