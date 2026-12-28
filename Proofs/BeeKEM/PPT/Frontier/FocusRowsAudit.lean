module

public import Proofs.BeeKEM.PPT.Frontier.FocusRows
public import Proofs.BeeKEM.PPT.Frontier.InspectMirrorClosure

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window Phase.Traffic

variable {A : Type} {enc : A ↪ Word} {M Q : Nat}

def focusCandidate (m q b : Nat) : MaskCode :=
  (bitTab (m+1) fun _ ↦ decide (b = q+2),
    bitTab (q+1) fun i ↦ decide (i+1 = b) || decide (b = q+2))

theorem focusCandidate_value (b : Fin (Q+3)) (t : Transcript (User M)) :
    focusCandidate M Q b.val = maskBits
      (((focusTable M Q).planWith (Checkpoints.every M Q).cut).selected b t) :=
  Prod.ext (bitTab_value (fun _ ↦ rfl)) (bitTab_value (fun _ ↦ rfl))

@[fun_prop] theorem focusCandidate_time {m q b : A → Nat}
    (hm : ComputableInPolyTime m enc encUnary) (hq : ComputableInPolyTime q enc encUnary)
    (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun a ↦ focusCandidate (m a) (q a) (b a)) enc maskEncoding := by
  have par := ComputableInPolyTime.fst enc encUnary
  have i := ComputableInPolyTime.snd enc encUnary
  have last := (hb.decide_eq' (unary_add' hq (.const 2))).comp par
  have chosen := (unary_add' i (.const 1)).decide_eq' (hb.comp par)
  unfold focusCandidate
  exact (bitTab_time (unary_add' hm (.const 1)) last).prod
    (bitTab_time (unary_add' hq (.const 1)) (bool_or' chosen last))

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

theorem focusRows_time (sz : Sizes S m q r) :
    ComputableInPolyTime (fun z ↦ q z+3) encUnary encUnary :=
  unary_add' sz.queries (.const 3)

def focusStart (q : Nat → Nat) (u : (CellInput × Nat) × Nat) : Bool :=
  let z := u.1.1.1.1.1.1
  decide (u.1.2 = q z + 2)

def focusRead (m q : Nat → Nat) (u : ((CellInput × Word) × Nat) × Nat) : Bool :=
  let z := u.1.1.1.1.1.1.1
  let dg := left u.1.1.2
  let log := left (right u.1.1.2)
  readBit (closeRows (m z) (q z) dg log (focusCandidate (m z) (q z) u.1.2)) u.2

def focus (sz : Sizes S m q r) (c : Bool) : Inspector where
  start := focusStart q
  decideRow := focusRead m q
  valid := valid m q
  pass := pass c
  startTime := by
    have par := ComputableInPolyTime.fst requestEncoding encUnary
    have z := Checks.sizeInput.comp par.fst'
    exact par.snd'.decide_eq' (unary_add' (sz.queries.comp z) (.const 2))
  readTime := by
    let header := encProd logEncoding encUnary
    have par := ComputableInPolyTime.fst header encUnary
    have z := Checks.sizeInput.comp par.fst'.fst'
    have hm := sz.members.comp z
    have hq := sz.queries.comp z
    have dg := left_time par.fst'.snd'
    have log := left_time (right_time par.fst'.snd')
    have a := focusCandidate_time hm hq par.snd'
    exact readBit_time.comp ((closeRows_time hm hq dg log a).prod
      (ComputableInPolyTime.snd header encUnary))
  fitTime := valid_time sz
  passTime := pass_time c

theorem focusRead_value (t : Ticket m q r (fun z ↦ q z+3)) (src : Word)
    (log : Transcript (User (m t.z))) (ok : Phase.Learning.Replayed log)
    (h : DagBound (q t.z) log.dag) (b : Fin (q t.z+3)) (i : Wide.Slot (q t.z)) :
    focusRead m q (((t.input src,reportCode (q t.z) log),b.val),i.val) =
      (t.rule (focusBook m q)).read b i (Pack.throughRow i log.log) := by
  simp only [focusRead, Ticket.input, cellInput, reportCode, left_pair, right_pair]
  rw [focusCandidate_value b log]
  exact closeRows_guard (focusTable (m t.z) (q t.z))
    (Checkpoints.every (m t.z) (q t.z)) b log ok h i

theorem focus_audits (p : Inputs S W m q r) (c flex : Bool)
    (t : Ticket m q r (fun z ↦ q z+3)) (f : MapKey (P t.z) (bits t.z))
    (v : t.Scene P bits) (src : Word) :
    t.Audits S f v ((historyHost W m q).format (channel S W m) q flex) src c
      (focus p.size c) (focusBook m q) := by
  refine ⟨fun _ _ ↦ rfl,?_⟩
  intro R s i qs win reach le guess
  have h := reached_bound reach le
  have ok := reached_replayed reach guess
  let log : Transcript (User (m t.z)) := ⟨Public.graph s,qs,guess,win⟩
  exact ⟨focusRead_value t src log ok h,valid_iff t src log h,pass_iff t src log h c⟩

theorem raw_focus (p : Inputs S W m q r) (c : Bool) :
    RawAudit p (channel S W m) (historyHost W m q)
      (focus p.size c) (focusBook m q) c :=
  fun t _ _ _ _ ↦ focus_audits p c false t _ _ _

theorem flex_focus (p : Inputs S W m q r) (c : Bool) :
    FlexAudit p (channel S W m) (historyHost W m q)
      (focus p.size c) (focusBook m q) c :=
  fun t _ _ _ _ _ ↦ focus_audits p c true t _ _ _

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
