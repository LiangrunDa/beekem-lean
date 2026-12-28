module

public import Proofs.BeeKEM.PPT.Frontier.FairAuditBlock

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select Live.Wide.Select.Common
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Phase.Private Phase.Private.Window Phase.Traffic
open Lottery.AddressSampler (rank)
open IdealSecret (Bits)

variable {A : Type} {enc : A ↪ Word} {M Q : Nat}

open Oracle.RandomBits (clipped)

variable {P : Nat → Suite} {bits m q r N : Nat → Nat} {S : Setup P bits} {W : Wire P}

abbrev fairTape (m q r N : Nat → Nat) := Extra.width r (Sampler.bitsFor (FairRows.bitsFor m q) N)

abbrev fairCount (N : Nat → Nat) := Sampler.size N (fun _ ↦ 1)

theorem fairRows_time (time : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fairCount N) encUnary encUnary :=
  unary_mul' time (.const 1)

theorem fairWidth_time (sz : Sizes S m q r) :
    ComputableInPolyTime (FairRows.bitsFor m q) encUnary encUnary :=
  unary_add' (unary_add' sz.members (.const 1)) (unary_add' sz.queries (.const 1))

def fairSample (m q N : Nat → Nat) (u : CellInput × Nat) : Word :=
  let z := u.1.1.1.1.1
  fairBlock (FairRows.bitsFor m q z) (N z) u.2 u.1.1.1.2

theorem fairSample_time (sz : Sizes S m q r) (time : ComputableInPolyTime N encUnary encUnary) :
    ComputableInPolyTime (fairSample m q N) requestEncoding encBits := by
  have cell := ComputableInPolyTime.fst cellEncoding encUnary
  have z := Checks.sizeInput.comp cell
  exact fairBlock_time ((fairWidth_time sz).comp z) (time.comp z)
    (ComputableInPolyTime.snd cellEncoding encUnary) cell.fst'.fst'.snd'

def fairStart (m q N : Nat → Nat) (u : (CellInput × Nat) × Nat) : Bool :=
  readBit (fairSample m q N u.1) u.2

def fairRead (m q N : Nat → Nat) (u : ((CellInput × Word) × Nat) × Nat) : Bool :=
  let z := u.1.1.1.1.1.1.1
  let dg := left u.1.1.2
  let log := left (right u.1.1.2)
  let v := fairSample m q N (u.1.1.1,u.1.2)
  readBit (closeRows (m z) (q z) dg log (fairCandidate (m z) (q z) v)) u.2

def fair (sz : Sizes S m q r) (time : ComputableInPolyTime N encUnary encUnary) (c : Bool) :
    Inspector where
  start := fairStart m q N
  decideRow := fairRead m q N
  valid := valid m q
  pass := pass c
  startTime := by
    have par := ComputableInPolyTime.fst requestEncoding encUnary
    exact readBit_time.comp (((fairSample_time sz time).comp par).prod
      (ComputableInPolyTime.snd requestEncoding encUnary))
  readTime := by
    let header := encProd logEncoding encUnary
    have par := ComputableInPolyTime.fst header encUnary
    have z := Checks.sizeInput.comp par.fst'.fst'
    have hm := sz.members.comp z
    have hq := sz.queries.comp z
    have dg := left_time par.fst'.snd'
    have log := left_time (right_time par.fst'.snd')
    have v := (fairSample_time sz time).comp (par.fst'.fst'.prod par.snd')
    have a := fairCandidate_time hm hq v
    exact readBit_time.comp ((closeRows_time hm hq dg log a).prod
      (ComputableInPolyTime.snd header encUnary))
  fitTime := valid_time sz
  passTime := pass_time c

theorem fairSample_value (t : Ticket m q (fairTape m q r N) (fairCount N)) (src : Word)
    (b : Fin (fairCount N t.z)) :
    fairSample m q N (t.input src,b.val) =
      List.ofFn ((rank (FairRows.bitsFor m q t.z)).symm (Sampler.pick
        (Sampler.ticket r (FairRows.bitsFor m q) N t.z t.a.val).2 b)) :=
  fairBlock_value t.a b

theorem fairStart_value (pos : ∀ z, 0 < N z)
    (t : Ticket m q (fairTape m q r N) (fairCount N)) (src : Word)
    (b : Fin (fairCount N t.z)) (x : User (m t.z)) :
    fairStart m q N ((t.input src,b.val),x.val) =
      (t.rule ((FairRows.sampler m q r).book N pos)).initial b x := by
  rw [fairStart, fairSample_value]
  exact readBit_ofFn _ (FairRows.startIndex (q t.z) x)

theorem fairRead_value (pos : ∀ z, 0 < N z)
    (t : Ticket m q (fairTape m q r N) (fairCount N)) (src : Word)
    (log : Transcript (User (m t.z))) (ok : Phase.Learning.Replayed log)
    (h : DagBound (q t.z) log.dag) (b : Fin (fairCount N t.z)) (i : Wide.Slot (q t.z)) :
    fairRead m q N (((t.input src,reportCode (q t.z) log),b.val),i.val) =
      (t.rule ((FairRows.sampler m q r).book N pos)).read b i (Pack.throughRow i log.log) := by
  simp only [fairRead, reportCode, left_pair, right_pair, fairSample_value t src b]
  simp only [Ticket.input, cellInput]
  rw [fairCandidate_value]
  let H := (FairRows.sampler m q r).book N pos
  let k := clipped q t.z t.k
  exact closeRows_guard (H.rows t.a.val t.z k) (H.field t.a.val t.z k) b log ok h i

theorem fair_audits (r : Nat → Nat) (p : Inputs S W m q (fairTape m q r N))
    (pos : ∀ z, 0 < N z) (time : ComputableInPolyTime N encUnary encUnary) (c flex : Bool)
    (t : Ticket m q (fairTape m q r N) (fairCount N)) (f : MapKey (P t.z) (bits t.z))
    (v : t.Scene P bits) (src : Word) :
    t.Audits S f v ((historyHost W m q).format (channel S W m) q flex) src c
      (fair p.size time c) ((FairRows.sampler m q r).book N pos) := by
  refine ⟨fairStart_value pos t src,?_⟩
  intro R s i qs win reach le guess
  have h := reached_bound reach le
  have ok := reached_replayed reach guess
  let log : Transcript (User (m t.z)) := ⟨Public.graph s,qs,guess,win⟩
  exact ⟨fairRead_value pos t src log ok h,valid_iff t src log h,pass_iff t src log h c⟩

theorem raw_fair (r : Nat → Nat) (p : Inputs S W m q (fairTape m q r N))
    (pos : ∀ z, 0 < N z) (time : ComputableInPolyTime N encUnary encUnary) (c : Bool) :
    RawAudit p (channel S W m) (historyHost W m q)
      (fair p.size time c) ((FairRows.sampler m q r).book N pos) c :=
  fun t _ _ _ _ ↦ fair_audits r p pos time c false t _ _ _

theorem flex_fair (r : Nat → Nat) (p : Inputs S W m q (fairTape m q r N))
    (pos : ∀ z, 0 < N z) (time : ComputableInPolyTime N encUnary encUnary) (c : Bool) :
    FlexAudit p (channel S W m) (historyHost W m q)
      (fair p.size time c) ((FairRows.sampler m q r).book N pos) c :=
  fun t _ _ _ _ _ ↦ fair_audits r p pos time c true t _ _ _

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Inspect
