module

public import Proofs.BeeKEMVariants.D1.Protocol.LogicLookup
public import Proofs.BeeKEMVariants.D1.Protocol.LogicTrace

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.D1Logic.Roll

open Security Security.Live Security.Live.Wide
open Security.PPT (Word)
open Security.PPT.Frontier Security.PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open BeeKEMVariants.Dynamic

abbrev State := Word × Word × Word

def encoding : State ↪ Word := encProd encBits (encProd encBits encBits)

def init (M Q : Nat) : State := (start (M-1) Q 0, Lookup.initial Q, initPatches Q)

def advance (M Q now : Nat) (st : State) (stop : Bool) (req d batch : Word) : State :=
  (tick (M-1) Q st.1 stop req d, Lookup.amendFor Q st.2.1 now d,
    savePatch Q (left st.1) d st.2.2 batch)

def cap (M Q t : Nat) :=
  pairBudget (stateBound (M-1) Q) (pairBudget Q (patchBound Q t))

section Time

variable {X : Type} {e : X ↪ Word} {M Q now t : X → Nat} {st : X → State}
    {stop : X → Bool} {req d batch : X → Word}

@[fun_prop] theorem init_time (hM : ComputableInPolyTime M e encUnary)
    (hQ : ComputableInPolyTime Q e encUnary) :
    ComputableInPolyTime (fun x ↦ init (M x) (Q x)) e encoding :=
  (start_time (unary_sub' hM (.const 1)) hQ (.const 0)).prod
    ((Lookup.initial_time hQ).prod (initPatches_time hQ))

@[fun_prop] theorem advance_time (hM : ComputableInPolyTime M e encUnary)
    (hQ : ComputableInPolyTime Q e encUnary) (hn : ComputableInPolyTime now e encUnary)
    (hs : ComputableInPolyTime st e encoding) (hstop : ComputableInPolyTime stop e encBool)
    (hr : ComputableInPolyTime req e encBits) (hd : ComputableInPolyTime d e encBits)
    (hb : ComputableInPolyTime batch e encBits) :
    ComputableInPolyTime
      (fun x ↦ advance (M x) (Q x) (now x) (st x) (stop x) (req x) (d x) (batch x))
      e encoding := by
  unfold encoding at hs
  exact (tick_time (unary_sub' hM (.const 1)) hQ hs.fst' hstop hr hd).prod
    ((Lookup.amendFor_time hQ hs.snd'.fst' hn hd).prod
      (savePatch_time hQ (left_time hs.fst') hd hs.snd'.snd' hb))

@[fun_prop] theorem cap_time (hM : ComputableInPolyTime M e encUnary)
    (hQ : ComputableInPolyTime Q e encUnary) (ht : ComputableInPolyTime t e encUnary) :
    ComputableInPolyTime (fun x ↦ cap (M x) (Q x) (t x)) e encUnary := by
  unfold cap pairBudget
  fun_prop

end Time

variable {A : Type} {P : Nat → Suite} {bits : Nat → Nat} {m Q : Nat}
    (W : PPT.Wire P) (z : Nat) (tr : D1Port.World P bits z Q (m+1) A)

def code (n : Nat) : State :=
  let d := (tr.step n).value.app.data
  (encode Q d.idx.state, Lookup.table d.idx.sent, patches W z d)

theorem init_eq (h : tr.anchor.val = 0) : init (m+1) Q = code W z tr 0 := by
  have first := start_value Q tr.anchor
  rw [h] at first
  rw [init, Nat.add_sub_cancel, first, Lookup.initial_value, code, tr.start]
  rfl

theorem code_eq (q : Fin Q) :
    code W z tr q.val =
      (encode Q (tr.idx q).state, Lookup.table (tr.idx q).sent, patches W z (tr.app q).data) := by
  have same : (tr.app q).data = (tr.step q.val).value.app.data := (tr.same q).1
  rw [code, ← same]
  rfl

theorem advance_eq (q : Fin Q) :
    advance (m+1) Q q.val (code W z tr q.val) (command requestCode (tr.cmd q)).1
      (command requestCode (tr.cmd q)).2.2 (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q)))
      (D1Port.patchCode W z (tr.patch q)) = code W z tr (q.val+1) := by
  rw [code_eq W z tr q, advance, Nat.add_sub_cancel]
  dsimp only
  rw [tick_value (tr.certified q).valid (sized_idx tr q).2 q (tr.cmd q),
    Lookup.atNext, core_encode]
  have saved := savePatch_value W (tr.app q).data q (tr.cmd q) (tr.patch q)
  rw [Stage.Trace.idx, saved, code, tr.last]
  rfl

private theorem req_eq {M Q n : Nat} {s : State} {stop : Bool} {r r' d b : Word}
    (h : stop = false → r = r') :
    advance M Q n s stop r d b = advance M Q n s stop r' d b := by
  cases stop with
  | false => rw [h rfl]
  | true => simp only [advance, tick, ite_true]

theorem advance_eq_of_req (q : Fin Q) (req : Word)
    (h : (command requestCode (tr.cmd q)).1 = false →
      req = (command requestCode (tr.cmd q)).2.2) :
    advance (m+1) Q q.val (code W z tr q.val) (command requestCode (tr.cmd q)).1 req
      (D1Port.decisionCode ((tr.idx q).plan (tr.cmd q))) (D1Port.patchCode W z (tr.patch q)) =
      code W z tr (q.val+1) := by
  exact (req_eq h).trans (advance_eq W z tr q)

section Size

open Security.Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {W z tr} {S : Setup P bits} {t : Nat}

theorem code_length (budget : D1Port.Budget S W z t tr) (n : Nat) (le : n ≤ Q) :
    (encoding (code W z tr n)).length ≤ cap (m+1) Q t := by
  have bound := Nat.mul_le_mul_right (m+1+1) le
  change (pair (encode Q (tr.step n).value.app.data.idx.state)
    (pair (Lookup.table (tr.step n).value.app.data.idx.sent)
      (patches W z (tr.step n).value.app.data))).length ≤ _
  rw [cap, Nat.add_sub_cancel]
  exact pairBudget_le (prefix_length tr _ bound)
    (pairBudget_le (Lookup.table_length _).le (patch_length budget _ bound))

end Size

end Proofs.BeeKEM.Variants.C1.D1Logic.Roll
