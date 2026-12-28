module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingFollow

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Routing

open Stage Feedback D1Wire

variable {z M Q : ℕ} {A : Type} {p : ℕ → ℕ}
    {i : Fin (q z+1)} {req : Request (Fin (m z+1))}
    {I : Inputs S W m q r} {g : Labels} {a : Program}
    {x : Bits (s z)} {y : Bits (t z)}
    {v : Live.Wide.Select.Meter.Actor (Fin (m z+1)) (Side.Raw P bits m z × Word) A}
    {X : Side.Supply S q m z}
    {tr : Trace (q z+1) (m z+1) (P z).PK (P z).SK (Bits (bits z)) (Side.Memo A)}

variable {d : Fin (m z+1)} {j : ℕ}

variable {B : ℕ → Type} {V : Side.Family P bits m r B}
    {k : ℕ} {w : ℕ → Bool} {u : Bits (r z)} {clock : Side.Clock bits q z}
    {J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)}

variable {tag : Labels}

def publishedInput (v : Word × Word) := (v.1,left (unpack v.2))

def query (M Q anchor : ℕ) (past : List (Word × Word)) (now : Word × Word) :=
  evaluate M Q anchor (past.map publishedInput) (publishedInput now)

theorem query_time {T : Type} {e : T ↪ Word}
    {M Q anchor : T → ℕ} {past : T → List (Word × Word)} {now : T → Word × Word}
    (hm : ComputableInPolyTime M e encUnary) (hq : ComputableInPolyTime Q e encUnary)
    (ha : ComputableInPolyTime anchor e encUnary)
    (hr : ComputableInPolyTime past e (encList PairCode))
    (hc : ComputableInPolyTime now e PairCode) :
    ComputableInPolyTime (fun z ↦ query (M z) (Q z) (anchor z) (past z) (now z))
      e (encList encBits) := by
  have read : ComputableInPolyTime publishedInput PairCode PairCode := by
    have all := ComputableInPolyTime.id' (encIn:=PairCode)
    exact all.fst'.prod (left_time (unpack_time.comp all.snd'))
  have snd := ComputableInPolyTime.snd e PairCode
  exact evaluate_time hm hq ha (mapWith (read.comp snd) id' hr) (read.comp hc)

def priorCalls (cmd : Fin Q → Command (M+1))
    (extra : Fin Q → Request (Fin (M+1)) → Word) : ℕ → List (Word × Word)
  | 0 => []
  | n+1 =>
    if h : n < Q then
      let j : Fin Q := ⟨n,h⟩
      match cmd j with
      | .inr r => priorCalls cmd extra n ++ [(requestCode r,extra j r)]
      | .inl _ => priorCalls cmd extra n
    else priorCalls cmd extra n

theorem prefix_eq (extra : Fin (q z+1) → Request (Fin (m z+1)) → Word)
    (same : ∀ i req, tr.cmd i = .inr req →
      unpack (extra i req) = history S W true tr (i.val+1))
    {n : ℕ} (le : n ≤ q z+1) :
    (priorCalls tr.cmd extra n).map publishedInput = before S W tr n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have old := ih (Nat.le_of_succ_le le)
    rw [priorCalls,before,dite_eq_left (show n < q z+1 from le),
      dite_eq_left (show n < q z+1 from le)]
    dsimp only
    cases cmd : tr.cmd ⟨n,le⟩ with
    | inl => exact old
    | inr req =>
      simp only [List.map_append,List.map_cons,List.map_nil,old,publishedInput,same _ _ cmd]
      rfl

theorem Match.query_eq (h : Match I g (Program.relay tag) V k w u x y clock X p J)
    (fit : Send.fits S W p) :
    let tr := witness (W:=W) g (Program.relay tag) V k u x y X p J
    let extra := fun i req ↦
      (sessionCall I g (Program.relay tag) V k w u x y clock X p J i req).reply.2
    tr.cmd i = .inr req →
      query (m z) (q z+1) tr.anchor.val (priorCalls tr.cmd extra i.val)
        (requestCode req,extra i req) =
      inspect (q z+1) tr.anchor i.val (unpack (extra i req)) := by
  intro tr extra cmd
  have seen : ∀ j r, tr.cmd j = .inr r →
      unpack (extra j r) = history S W true tr (j.val+1) := fun _ _ called ↦ h.release called
  erw [query,prefix_eq extra seen i.isLt.le,publishedInput,seen i req cmd]
  exact (h.aligned fit).evaluate_eq cmd

theorem Match.query_success (h : Match I g (Program.relay tag) V k w u x y clock X p J)
    (fit : Send.fits S W p) :
    let tr := witness (W:=W) g (Program.relay tag) V k u x y X p J
    let extra := fun i req ↦
      (sessionCall I g (Program.relay tag) V k w u x y clock X p J i req).reply.2
    tr.cmd i = .inr req → Send.received tr i d j →
      query (m z) (q z+1) tr.anchor.val (priorCalls tr.cmd extra i.val)
        (requestCode req,extra i req) =
        ((tr.base (i.val+1)).state.hist.inbox d \ (tr.idx i).state.hist.inbox d).sort.map
          (fun l ↦ Counts.name (Head.LocalName.address (tr.idx i).state l)) := by
  intro tr extra cmd got
  exact (h.query_eq fit cmd).trans (h.indices fit cmd got)

theorem Match.direct (h : Match I g (Program.relay tag) V k w u x y clock X p J)
    (fit : Send.fits S W p) :
    let tr := witness (W:=W) g (Program.relay tag) V k u x y X p J
    let extra := fun i req ↦
      (sessionCall I g (Program.relay tag) V k w u x y clock X p J i req).reply.2
    tr.cmd i = .inr req → Send.received tr i d j →
      let now := unpack (extra i req)
      ∀ label ∈ query (m z) (q z+1) tr.anchor.val (priorCalls tr.cmd extra i.val)
          (requestCode req,extra i req),
        ∃ name : Head.LocalName.Name (Fin (m z+1)), ∃ f,
          Counts.name name = label ∧
          fetch tr.anchor i.val (right now) (.inl name) = some f ∧
          (Meta.cachePacket f).id = .inl name ∧
          Meta.encode tr.anchor f ∈ slots i.val (right now) ∧
          f.fits ∧ f.group = g.group z := by
  intro tr extra cmd got now label mem
  have eq := h.query_eq fit cmd
  have seen : now = history S W true tr (i.val+1) := h.release cmd
  rw [seen]
  apply (h.aligned fit).retrievable cmd got
  rw [←seen]
  exact eq ▸ mem

theorem Match.query_empty (h : Match I g (Program.relay tag) V k w u x y clock X p J)
    (fit : Send.fits S W p) :
    let tr := witness (W:=W) g (Program.relay tag) V k u x y X p J
    let extra := fun i req ↦
      (sessionCall I g (Program.relay tag) V k w u x y clock X p J i req).reply.2
    tr.cmd i = .inr req → (∀ d j, ¬Send.received tr i d j) →
      query (m z) (q z+1) tr.anchor.val (priorCalls tr.cmd extra i.val)
        (requestCode req,extra i req) = [] := by
  intro tr extra cmd no
  refine (h.query_eq fit cmd).trans ?_
  rw [h.release cmd]
  exact (h.aligned fit).quiet cmd no

theorem Match.links (h : Match I g (Program.relay tag) V k w u x y clock X p J)
    (fit : Send.fits S W p) :
    let tr := witness (W:=W) g (Program.relay tag) V k u x y X p J
    let old := right (unpack
      (sessionCall I g (Program.relay tag) V k w u x y clock X p J i req).reply.2)
    tr.cmd i = .inr req →
    ∀ key f, fetch tr.anchor i.val old key = some f →
      ∀ ref ∈ (Meta.cachePacket f).refs, ∃ t, fetch tr.anchor i.val old ref = some t ∧
        (Meta.cachePacket t).id = ref ∧ Meta.encode tr.anchor t ∈ slots i.val old ∧
        t.fits ∧ t.group = g.group z := by
  intro tr old cmd
  have prev : old = history S W true tr i.val := by
    unfold old
    rw [h.release cmd,update_cell cmd S W,right_pair]
  rw [prev]
  intro key f found ref hit
  exact (h.aligned fit).follow i.isLt.le (fun b lt ↦ all_before tr cmd b lt.le) found hit

theorem unique_label {u v : Head.LocalName.Name (Fin M)}
    (same : Counts.name u = Counts.name v) : u = v := by
  have sender := congrArg (fun w ↦ (left w).length) same
  have count := congrArg (fun w ↦ (right w).length) same
  simp only [Counts.name,Counts.label,left_pair,right_pair,unaryWord_length] at sender count
  exact Prod.ext (Fin.ext sender) count

theorem Match.replay (h : Match I g (Program.relay tag) V k w u x y clock X p J)
    (fit : Send.fits S W p)
    {xs : List (Meta.Item (m z+1))} {start stop : Head.LocalName.Cache (Fin (m z+1))} :
    let tr := witness (W:=W) g (Program.relay tag) V k u x y X p J
    let old := right (unpack
      (sessionCall I g (Program.relay tag) V k w u x y clock X p J i req).reply.2)
    tr.cmd i = .inr req → Head.LocalName.Path (Meta.pool tr i.val) start xs stop →
    let fs := retrieve tr.anchor i.val old (xs.map (·.id))
    fs.length = xs.length ∧ fs.map Meta.cachePacket = xs ∧
      (∀ t ∈ fs, Meta.encode tr.anchor t ∈ slots i.val old) ∧
      ∀ auth : Meta.Auth (m z+1),
        (∀ t ∈ fs, auth t.info.header.name.1 (Meta.signed tr.anchor t) t.auth = true) →
        Meta.intake tr.anchor auth (g.group z) (fs.map (Meta.encode tr.anchor)) = some xs := by
  intro tr old cmd path
  have prev : old = history S W true tr i.val := by
    unfold old
    rw [h.release cmd,update_cell cmd S W,right_pair]
  rw [prev]
  exact (h.aligned fit).transfer i.isLt.le (fun b lt ↦ all_before tr cmd b lt.le) path

end Routing
end BeeKEMVariants.Dynamic.D1Transit
