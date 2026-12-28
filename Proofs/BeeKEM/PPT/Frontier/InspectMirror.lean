module

public import Proofs.BeeKEM.PPT.Frontier.InspectMirrorFlags
import Mathlib.Data.List.GetD

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common

variable {A : Type} {enc : A ↪ Word} {Q : Nat} {g : DAG} {s : View}

variable {M : Nat}

open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private.Window Phase.Traffic

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {S : Setup P bits} {W : Wire P}

theorem mirrorRows_time (sz : Sizes S m q r) (d : Nat) :
    ComputableInPolyTime (mirrorRows m q d) encUnary encUnary :=
  unary_mul' (.const 2) (pageWidth_time d sz.members sz.queries)

def mirrorStart (m q : Nat → Nat) (d : Nat) (u : (CellInput × Nat) × Nat) : Bool :=
  let z := u.1.1.1.1.1.1
  mirInit (m z) (q z) d u.1.2 u.2

def mirrorRead (m q : Nat → Nat) (d : Nat) (u : ((CellInput × Word) × Nat) × Nat) : Bool :=
  let z := u.1.1.1.1.1.1.1
  let dg := left u.1.1.2
  let log := left (right u.1.1.2)
  readBit (closeRows (m z) (q z) dg log (mirCandidate (m z) (q z) d u.1.2 log)) u.2

def mirror (d : Nat) (sz : Sizes S m q r) (c : Bool) : Inspector where
  start := mirrorStart m q d
  decideRow := mirrorRead m q d
  valid := valid m q
  pass := pass c
  startTime := by
    have par := ComputableInPolyTime.fst requestEncoding encUnary
    have z := Checks.sizeInput.comp par.fst'
    exact mirInit_time d (sz.members.comp z) (sz.queries.comp z) par.snd'
      (ComputableInPolyTime.snd requestEncoding encUnary)
  readTime := by
    let header := encProd logEncoding encUnary
    have par := ComputableInPolyTime.fst header encUnary
    have z := Checks.sizeInput.comp par.fst'.fst'
    have hm := sz.members.comp z
    have hq := sz.queries.comp z
    have dg := left_time par.fst'.snd'
    have log := left_time (right_time par.fst'.snd')
    have a := mirCandidate_time d hm hq par.snd' log
    exact readBit_time.comp ((closeRows_time hm hq dg log a).prod
      (ComputableInPolyTime.snd header encUnary))
  fitTime := valid_time sz
  passTime := pass_time c

theorem mirrorRead_value (d : Nat) (t : Ticket m q r (mirrorRows m q d)) (src : Word)
    (log : Transcript (User (m t.z))) (ok : Phase.Learning.Replayed log)
    (h : DagBound (q t.z) log.dag) (l : Fin (mirrorRows m q d t.z)) (i : Wide.Slot (q t.z)) :
    mirrorRead m q d (((t.input src,reportCode (q t.z) log),l.val),i.val) =
      (t.rule (mirrorBook m q d)).read l i (Pack.throughRow i log.log) := by
  simp only [mirrorRead, Ticket.input, cellInput, reportCode, left_pair, right_pair]
  rw [mirCandidate_value l log ok]
  exact closeRows_guard (Bands.Mirror.basis (m t.z) (q t.z) d)
    (Bands.feature (m t.z) (q t.z)) l log ok h i

theorem mirror_audits (d : Nat) (p : Inputs S W m q r) (c flex : Bool)
    (t : Ticket m q r (mirrorRows m q d)) (f : MapKey (P t.z) (bits t.z))
    (v : t.Scene P bits) (src : Word) :
    t.Audits S f v ((historyHost W m q).format (channel S W m) q flex) src c
      (mirror d p.size c) (mirrorBook m q d) := by
  refine ⟨fun l x ↦ mirInit_value l x,?_⟩
  intro R s i qs win reach le guess
  have h := reached_bound reach le
  have ok := reached_replayed reach guess
  let log : Transcript (User (m t.z)) := ⟨Public.graph s,qs,guess,win⟩
  exact ⟨mirrorRead_value d t src log ok h,valid_iff t src log h,pass_iff t src log h c⟩

theorem raw_mirror (p : Inputs S W m q r) (d : Nat) (c : Bool) :
    RawAudit p (channel S W m) (historyHost W m q)
      (mirror d p.size c) (mirrorBook m q d) c :=
  fun t _ _ _ _ ↦ mirror_audits d p c false t _ _ _

theorem flex_mirror (p : Inputs S W m q r) (d : Nat) (c : Bool) :
    FlexAudit p (channel S W m) (historyHost W m q)
      (mirror d p.size c) (mirrorBook m q d) c :=
  fun t _ _ _ _ _ ↦ mirror_audits d p c true t _ _ _

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
