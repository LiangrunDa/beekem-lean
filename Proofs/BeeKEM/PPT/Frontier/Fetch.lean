module

public import Proofs.BeeKEM.PPT.Frontier.ReadGrid

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}
    {M Q : Nat} {z : Nat} {A : Type} {enc : A ↪ Word}

open IdealSecret (Bits)

def missingRoot (st : Word) (i : Nat) (seen : Word) : Word :=
  outcome st i seen (present (labelWord 6 []))

def updateAt (g : Word) (i : Nat) : Bool :=
  decide ((left (get (messages g) i)).length = 2)

variable (B : Builder)

def fetchOut (M Q h limit cost : Nat) (pad samples grid st : Word) (u : Nat) (ctr : Word) : Word :=
  if hasEvent (left st) then
    let g := right (left st)
    let e := findEvent g u ctr
    let i := foundId e
    if hasEvent e && updateAt g i && !usedBefore Q (right st) u ctr then
      let v := chooseRoot Q h limit cost pad samples grid i (priorTree B g i)
      let next := noteUse M Q (right st) u ctr
      outcome (pair (left st) next) i (seenIds g) (present (labelWord 7 v))
    else missingRoot st i (seenIds g)
  else missingRoot st 0 (viewCode ∅)

variable (S : Setup P bits) (W : Wire P) (z Q : Nat)

theorem updateAt_value (g : Public.Group (User M) (P z)) {i : Nat} (hi : i < Q+2) :
    updateAt (groupCode W z Q g) i = g.net.isUpdate i := by
  rw [updateAt, messages_value, get_msgArray W z Q _ hi, Network.isUpdate]
  cases g.net.msg i <;>
    simp only [msgCode, addMsg, removeMsg, updateMsg, left_pair, TreeStack.size_unary] <;> rfl

theorem fetchOut_value {h : Nat} (hh : 0 < h) (limit : Nat) (pad : Bits (bits z))
    (samples : Position.Prefix (Bits (bits z)) (Q+1)) (grid : Plain.Grid (bits z) Q h)
    (s : Public.State (User M) (P z)) (u : User M) (c : Nat) (req : Request (User M))
    (le : Public.boundary s.1 ≤ Q+2) :
    let a := Public.fetch s u c
    let y := Varying.Meter.reply limit (Position.extend samples pad) (Plain.read hh pad grid) req a
    fetchOut B M Q h limit req.cost (List.ofFn pad) (samplesCode samples) (gridCode grid)
      (stateCode W z Q s) u.val (encNat c) =
        resultCode S W z Q ⟨a.state, some y, a.op, a.seen, a.autoWin⟩ := by
  rcases s with ⟨_|g,used⟩
  · by_cases mem : (u,c) ∈ used <;>
      simp only [fetchOut, stateCode, left_pair, hasEvent_code, Option.isSome_none,
        Bool.false_eq_true, ite_false, Public.fetch, Public.read, mem, ite_true] <;> rfl
  change g.rank ≤ Q+2 at le
  have proj : right (maybeCode (groupCode W z Q) (some g)) = groupCode W z Q g := right_pair _ _
  dsimp only
  simp only [fetchOut, stateCode, left_pair, right_pair, hasEvent_code, Option.isSome_some,
    ite_true, proj, findEvent_value W z Q g u le, foundId_value, seenIds_value, Public.fetch,
    Public.read, Option.bind_some, Public.Group.root, Varying.Meter.reply]
  rcases Option.eq_none_or_eq_some (g.index u c) with hit | ⟨i,hit⟩
  · by_cases mem : (u,c) ∈ used <;> simp only [hit, mem, ite_true, ite_false] <;> rfl
  · obtain ⟨seen, author, _⟩ := event_limits hit
    have hi := seen_bound Q g le i seen
    have hc := index_bound le hit
    have same := chooseRoot_value W z hh pad grid
      (⟨u,i,g.net.materialize (g.net.dag.past i)⟩ : Public.Root (User M) (P z))
      samples limit req.cost
    dsimp only at same
    simp only [hit, Option.isSome_some, Option.getD_some, updateAt_value W z Q g hi,
      usedBefore_value used u hc, noteUse_value used u hc, priorTree_value B W z Q g hi,
      same, Option.bind_some, seen, author, true_and]
    by_cases mem : (u,c) ∈ used <;> by_cases upd : g.net.isUpdate i = true <;>
      simp only [upd, mem, decide_true, decide_false, Bool.not_true, Bool.not_false, Bool.and_true,
        Bool.and_false, Bool.false_eq_true, ite_true, ite_false] <;> rfl

@[fun_prop] theorem missingRoot_time {st seen : A → Word} {i : A → Nat}
    (hst : ComputableInPolyTime st enc encBits) (hi : ComputableInPolyTime i enc encUnary)
    (hseen : ComputableInPolyTime seen enc encBits) :
    ComputableInPolyTime (fun arg ↦ missingRoot (st arg) (i arg) (seen arg)) enc encBits := by
  unfold missingRoot
  fun_prop

@[fun_prop] theorem updateAt_time {g : A → Word} {i : A → Nat}
    (hg : ComputableInPolyTime g enc encBits) (hi : ComputableInPolyTime i enc encUnary) :
    ComputableInPolyTime (fun arg ↦ updateAt (g arg) (i arg)) enc encBool := by
  exact (length_bits.comp (left_time (get_time (messages_time hg) hi))).decide_eq' (.const 2)

@[fun_prop] theorem fetchOut_time {m q h limit cost u : A → Nat}
    {pad samples grid st ctr : A → Word}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hh : ComputableInPolyTime h enc encUnary) (hlimit : ComputableInPolyTime limit enc encUnary)
    (hcost : ComputableInPolyTime cost enc encUnary) (hpad : ComputableInPolyTime pad enc encBits)
    (hsamples : ComputableInPolyTime samples enc encBits)
    (hgrid : ComputableInPolyTime grid enc encBits) (hst : ComputableInPolyTime st enc encBits)
    (hu : ComputableInPolyTime u enc encUnary) (hctr : ComputableInPolyTime ctr enc encBits) :
    ComputableInPolyTime (fun arg ↦ fetchOut B (m arg) (q arg) (h arg) (limit arg) (cost arg)
    (pad arg) (samples arg) (grid arg) (st arg) (u arg) (ctr arg)) enc encBits := by
  have s := left_time hst
  have g := right_time s
  have used := right_time hst
  have e := findEvent_time g hu hctr
  have i := foundId_time e
  have seen := seenIds_time g
  have hit := bool_and' (bool_and' (hasEvent_time e) (updateAt_time g i))
    (bool_not.comp (usedBefore_time hq used hu hctr))
  have v := chooseRoot_time hq hh hlimit hcost hpad hsamples hgrid i (priorTree_time B g i)
  have next := noteUse_time hm hq used hu hctr
  have good := outcome_time (pair_time s next) i seen (present_time (labelWord_time (.const 7) v))
  exact (hasEvent_time s).ite (hit.ite good (missingRoot_time hst i seen))
    (missingRoot_time hst (.const 0) (.const _))

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
