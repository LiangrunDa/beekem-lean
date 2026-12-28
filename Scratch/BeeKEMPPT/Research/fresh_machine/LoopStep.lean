import Scratch.BeeKEMPPT.Research.fresh_machine.LoopSpec

noncomputable section
namespace Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop

open IdealSecret Live Live.Wide PPT PPT.Frontier Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Live.Wide.Select.Meter (Actor)

variable {X : Type} {enc : X ↪ Word}

open Record Record.Original
variable {P : ℕ → Suite} {bits : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {H : Scene (P z) M Q (bits z)} {B : Code X} {x : X}
    {a : Driver} {bound : ℕ → ℕ} {J : B.Budget enc bound}

def sender (W : Wire P) (z : ℕ) (v : Sender (P z) M) :=
  Fields.pair (unaryWord v.1.val) (treeCode W z v.2)

def live (W : Wire P) (z : ℕ) (H : Scene (P z) M Q (bits z))
    (s : Scene.State (P z) M) (log : List (Query (User M))) (passed : Bool) :=
  active (stateCode W z Q s) (logCode log) (H.post && passed)

structure Matches (S : Setup P bits) (W : Wire P) (z : ℕ)
    (H : Scene (P z) M Q (bits z)) (B : Code X) (x : X)
    (U : Scene.State (P z) M → Prop) : Prop where
  members : B.m x = M
  queries : B.q x = Q
  window : B.k x = H.k
  phase : B.post x = H.post
  initial : U (none,∅)
  step : ∀ s, U s → Public.boundary s.1 < Q+2 → ∀ req, U (H.I.plain H.k s req).state
  size : ∀ s, U s → Public.boundary s.1 ≤ Q+2 → (stateCode W z Q s).length ≤ B.space x
  watch : ∀ s, U s → Public.boundary s.1 < Q+2 → ∀ req,
    B.watch x (stateCode W z Q s) (requestCode req) =
      maybeCode (sender W z) (Original.inspect H.i s req)
  play : ∀ s, U s → Public.boundary s.1 < Q+2 → ∀ req passed,
    B.play x passed (stateCode W z Q s) (requestCode req) =
      TrialRun.print S W z Q
        (TrialRun.step H.I H.k H.i H.t H.pad H.out H.pairs H.post H.datum passed s req)

def change (S : Setup P bits) (W : Wire P) (z : ℕ) (H : Scene (P z) M Q (bits z))
    (s : Scene.State (P z) M) (log : List (Query (User M))) (passed : Bool)
    (req : Request (User M)) : Word × Word :=
  match H.peek s req with
  | some v => (present (present (sender W z v)),absent)
  | none =>
    match H.response passed s req with
    | none => (present (if H.post then [false] else absent),absent)
    | some v =>
      let a := H.I.plain H.k s req
      (live W z H a.state (log ++ [req.record a]) v.1,present (responseCode S W z v.2))

variable {U : Scene.State (P z) M → Prop}

theorem has_live (st log : Word) (passed : Bool) : hasEvent (active st log passed) = false := by
  simp [active,hasEvent,left_pair]

theorem has_present (w : Word) : hasEvent (present w) = true := by
  simp [present,hasEvent,left_pair]

theorem has_absent : hasEvent absent = false := by
  simp [absent,hasEvent,left_pair]

theorem record_sent (passed : Bool) (req : Request (User M)) (a : Public.Frame (User M) (P z))
    (v : Option (Bool × Phase.Answer (User M) (P z) (bits z))) :
    req.record (sent passed a v).2 = req.record a := by
  cases req <;> rfl

theorem Matches.call (ok : Matches S W z H B x U)
    (s : Scene.State (P z) M) (hs : U s) (room : Public.boundary s.1 < Q+2)
    (log : List (Query (User M))) (passed : Bool) (req : Request (User M)) :
    B.system.call ((x,live W z H s log passed),requestCode req) =
      change S W z H s log passed req := by
  have right : Fields.right (live W z H s log passed) =
      hostWord (stateCode W z Q s) 0 (logCode log) (H.post && passed) := right_pair _ _
  have left : Fields.left (Fields.right (live W z H s log passed)) = stateCode W z Q s := by
    rw [right,hostWord,left_pair]
  have none : hasEvent (live W z H s log passed) = false := has_live _ _ _
  dsimp only [Code.system]
  rw [left, right, Host.won_value, ok.watch s hs room, ok.play s hs room,ok.phase]
  let a := H.I.plain H.k s req
  let v := H.response passed s req
  change handle H.post (live W z H s log passed) (requestCode req)
      (maybeCode (sender W z) (Original.inspect H.i s req))
      ((sent (H.post && passed) a v).1,resultCode S W z Q (sent (H.post && passed) a v).2)
      = _
  rw [handle,none,right,Host.advance_value S W z Q _ _ _ _ req _ rfl, record_sent]
  simp only [change,live,Scene.peek,Host.logPart_value]
  rw [show H.response passed s req = v from rfl]
  generalize Original.inspect H.i s req = o
  cases H.post <;> cases o <;> cases v <;>
    simp [sent,maybeCode,has_present,has_absent,hostWord,left_pair,a]

theorem change_short (S : Setup P bits) (W : Wire P) (z : ℕ) (H : Scene (P z) M Q (bits z))
    (s : Scene.State (P z) M) (room : Public.boundary s.1 ≤ Q+2)
    (log : List (Query (User M))) (passed : Bool) (req : Request (User M)) :
    change S W z H s log passed (shortRequest Q req) = change S W z H s log passed req := by
  have eq : logCode (log ++ [(shortRequest Q req).record (H.I.plain H.k s req)]) =
      logCode (log ++ [req.record (H.I.plain H.k s req)]) := by
    simp [logCode,shortRequest_record]
  simp only [change,H.peek_short s req,H.response_short passed s req room,
    shortRequest_plain H.I H.k s req room,live,eq]

structure Good (Q : ℕ) (U : Scene.State (P z) M → Prop)
    (s : Scene.State (P z) M) (log : List (Query (User M))) : Prop where
  stable : U s
  room : Public.boundary s.1 ≤ log.length + 1
  within : Inspect.Within log.length s.1
  entries : ∀ e ∈ log, (queryCode e).length ≤ Inspect.entryBudget M Q

theorem Matches.first (ok : Matches S W z H B x U) : Good Q U (none,∅) [] :=
  ⟨ok.initial,le_rfl,.empty,fun _ h ↦ nomatch h⟩

theorem Matches.after (ok : Matches S W z H B x U)
    {s : Scene.State (P z) M} {log : List (Query (User M))}
    (hs : Good Q U s log) (le : log.length < Q+1) (req : Request (User M)) :
    let a := H.I.plain H.k s req
    Good Q U a.state (log ++ [req.record a]) := by
  have room := hs.room.trans_lt (Nat.succ_lt_succ le)
  dsimp only
  refine ⟨ok.step s hs.stable room req,?_,?_,?_⟩
  · rw [List.length_append,List.length_singleton]
    exact (H.I.plain_growth H.k s req).trans (Nat.succ_le_succ hs.room)
  · rw [List.length_append,List.length_singleton]
    exact hs.within.plain H.I H.k req
  intro e mem
  rcases List.mem_append.mp mem with h|h
  · exact hs.entries e h
  rw [List.mem_singleton.mp h]
  refine Inspect.entryBudget_le req _ (hs.within.op le.le H.I H.k req) ?_
  rintro u rfl
  exact hs.within.snap le.le H.I H.k u

theorem Matches.live_size (ok : Matches S W z H B x U)
    {s : Scene.State (P z) M} {log : List (Query (User M))}
    (hs : Good Q U s log) (le : log.length ≤ Q+1) (passed : Bool) :
    (live W z H s log passed).length ≤ B.liveCap x := by
  have state := ok.size s hs.stable (hs.room.trans (Nat.succ_le_succ le))
  have l : (logCode log).length ≤ Inspect.logBudget M Q := by
    refine listBudget_le (by simpa using le) ?_
    intro y hy
    obtain ⟨e, mem, rfl⟩ := List.mem_map.mp hy
    exact hs.entries e mem
  have f : (flagCode (H.post && passed)).length ≤ 1 := by unfold flagCode; split <;> decide
  simp only [live,active,hostWord,TreeStack.size_pair,List.length_nil,unaryWord_length,
    Code.liveCap,ok.members,ok.queries]
  omega

theorem Matches.lengths (ok : Matches S W z H B x U) (J : B.Budget enc bound)
    {s : Scene.State (P z) M} {log : List (Query (User M))}
    (hs : Good Q U s log) (le : log.length < Q+1)
    (passed : Bool) (req : Request (User M)) :
    let r := change S W z H s log passed req
    r.1.length ≤ J.limit (enc x).length ∧ r.2.length ≤ J.limit (enc x).length := by
  have room := hs.room.trans_lt (Nat.succ_lt_succ le)
  have t : (requestCode (shortRequest Q req)).length ≤ B.reqCap x := by
    rw [Code.reqCap,ok.members,ok.queries]
    exact shortRequest_length Q req
  have v := J.call x _ _ (ok.live_size hs le.le passed) t
  rw [ok.call s hs.stable room, change_short S W z H s room.le] at v
  exact v

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop
