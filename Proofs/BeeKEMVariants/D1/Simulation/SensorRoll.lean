module

public import Proofs.BeeKEMVariants.D1.Simulation.SensorRollTrace
public import Proofs.BeeKEMVariants.D1.Protocol.LogicLookup
public import Proofs.BeeKEMVariants.D1.Protocol.LogicTrace

@[expose] public section

namespace BeeKEMVariants.Dynamic.Embedding.Sensor.Roll

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security IdealSecret Oracle.OneKey.Meter ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier Replay Controller

open Fields (readBit readBit_ofFn bitTab bitTab_value allBelow allBelow_iff)

open Proofs.BeeKEM.Variants.C1

open Stage (Trace)

def active (decision : Word) : Bool :=
  decide (D1Logic.kind decision = 2) && D1Logic.rotate (Fields.right decision)

def addresses (M now k : ℕ) (core decision sent : Word) : List ℕ :=
  (D1Logic.exposeList core decision k).map (D1Logic.Lookup.member M sent now)

def update (M Q target now k : ℕ) (core decision sent : Word) (st : State) : State :=
  advance (Q*(M+1)) target now st (active decision) (addresses M now k core decision sent)

theorem update_length (M Q target now k : ℕ) (core decision sent : Word) (st : State) :
    (encoding (update M Q target now k core decision sent st)).length = size (Q*(M+1)) :=
  advance_length ..

section Timing
variable {X : Type} {e : X ↪ Word} {M Q target now k : X → ℕ}
    {core decision sent : X → Word} {st : X → State}

@[fun_prop] theorem active_time (hd : ComputableInPolyTime decision e encBits) :
    ComputableInPolyTime (fun x ↦ active (decision x)) e encBool :=
  bool_and' ((D1Logic.kind_time hd).decide_eq' (.const 2))
    (D1Logic.rotate_time (Fields.right_time hd))

@[fun_prop] theorem addresses_time (hM : ComputableInPolyTime M e encUnary)
    (hn : ComputableInPolyTime now e encUnary) (hk : ComputableInPolyTime k e encUnary)
    (hc : ComputableInPolyTime core e encBits) (hd : ComputableInPolyTime decision e encBits)
    (hs : ComputableInPolyTime sent e encBits) :
    ComputableInPolyTime (fun x ↦ addresses (M x) (now x) (k x) (core x)
      (decision x) (sent x)) e (encList encUnary) := by
  have v := ComputableInPolyTime.fst e encUnary
  have i := ComputableInPolyTime.snd e encUnary
  have one := D1Logic.Lookup.member_time (hM.comp v) (hs.comp v) (hn.comp v) i
  exact mapWith one id' (D1Logic.exposeList_time hc hd hk)

@[fun_prop] theorem update_time (hM : ComputableInPolyTime M e encUnary)
    (hQ : ComputableInPolyTime Q e encUnary) (ht : ComputableInPolyTime target e encUnary)
    (hn : ComputableInPolyTime now e encUnary) (hk : ComputableInPolyTime k e encUnary)
    (hc : ComputableInPolyTime core e encBits) (hd : ComputableInPolyTime decision e encBits)
    (hs : ComputableInPolyTime sent e encBits) (hst : ComputableInPolyTime st e encoding) :
    ComputableInPolyTime (fun x ↦ update (M x) (Q x) (target x) (now x) (k x)
      (core x) (decision x) (sent x) (st x)) e encoding :=
  advance_time (unary_mul' hQ (unary_add' hM (.const 1))) ht hn hst
    (active_time hd) (addresses_time hM hn hk hc hd hs)

end Timing

variable {M Q : ℕ}

theorem active_eq (idx : Stage.Index Q M) (cmd : Stage.Command M) :
    active (D1Port.decisionCode (idx.plan cmd)) = idx.live cmd := by
  rw [active,D1Logic.Lookup.flag_value,← D1Logic.decision_eq,Stage.Index.live,Stage.Index.event]
  cases idx.plan cmd with
  | publish a =>
    cases a <;> simp [D1Logic.decision,D1Logic.post,Fields.right_pair,
      D1Logic.rotate,D1Logic.ev,Event.row]
  | _ => rfl

theorem addresses_eq (idx : Stage.Index Q M) (cmd : Stage.Command M) (q : Fin Q)
    (k : ℕ) (bound : idx.state.hist.rank ≤ Q+2) :
    addresses M q.val k (D1Logic.code Q idx.state.owner idx.state.hist)
      (D1Port.decisionCode (idx.plan cmd)) (D1Logic.Lookup.table idx.sent) =
    ((Stage.exposeList k idx cmd).map (Stage.memberOf idx q)).map Fin.val := by
  rw [addresses,D1Logic.exposeList_value bound cmd k,List.map_map]
  exact congrArg (fun f ↦ (Stage.exposeList k idx cmd).map f)
    (funext (D1Logic.Lookup.member_value idx q))

variable {P S W A : Type} (tr : Trace Q M P S W A)

theorem room (q : Fin Q) : (tr.idx q).state.hist.rank ≤ Q+2 := by
  cases M with
  | zero => exact False.elim ((Nat.lt_irrefl _) tr.hm)
  | succ m => exact (D1Logic.sized_idx tr q).2.le

theorem update_eq (j q : Fin Q) :
    update M Q j.val q.val tr.k
      (D1Logic.code Q (tr.idx q).state.owner (tr.idx q).state.hist)
      (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q)))
      (D1Logic.Lookup.table (tr.idx q).sent) (report tr j q.val) =
      report tr j (q.val+1) := by
  rw [update,active_eq,addresses_eq _ _ _ _ (room tr q)]
  exact advance_eq tr j q

end BeeKEMVariants.Dynamic.Embedding.Sensor.Roll
