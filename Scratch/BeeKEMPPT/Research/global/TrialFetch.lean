import Scratch.BeeKEMPPT.Research.global.TrialRead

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
#print axioms readOut_value
#print axioms readOut_time
end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun
