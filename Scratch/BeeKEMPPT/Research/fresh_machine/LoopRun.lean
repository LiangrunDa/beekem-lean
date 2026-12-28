import Scratch.BeeKEMPPT.Research.fresh_machine.LoopStep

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

variable {U : Scene.State (P z) M → Prop}

def cap (J : B.Budget enc bound) (x : X) := PPT.Frontier.capacity enc J.c J.d x

def roll (J : B.Budget enc bound) (a : Driver) (x : X) (n : ℕ) (v : Word) : Word :=
  B.system.result (wrapped a) x
    ((fun s ↦ (B.system.advance (wrapped a) x s).take (cap J x))^[n] v)

theorem frame_short (J : B.Budget enc bound) (x : X) (host user : Word)
    (hs : host.length ≤ B.liveCap x + J.limit (enc x).length)
    (hu : user.length ≤ bound (J.limit (enc x).length)) :
    (frame (host,user)).length ≤ cap J x := by
  refine le_trans ?_ (J.frame x)
  simp only [frame,length_encProd,encBits_apply]
  omega

theorem roll_fixed (n : ℕ) (v : Word)
    (short : v.length ≤ cap J x) (fix : B.system.advance (wrapped a) x v = v) :
    roll J a x n v = B.system.result (wrapped a) x v := by
  have h : (B.system.advance (wrapped a) x v).take (cap J x) = v := by
    rw [fix,List.take_of_length_le short]
  exact congrArg _ (Function.iterate_fixed (f := fun s ↦
    (B.system.advance (wrapped a) x s).take (cap J x)) h n)

theorem roll_ask (n : ℕ) (host actor req : Word)
    (ask : a.move actor = (false,false,req)) (u : Word × Word)
    (call : B.system.call ((x,host),req) = u) :
    roll J a x (n+1) (frame (host,actor)) =
      roll J a x n ((frame (u.1,(wrapped a).resume (actor,u.2))).take (cap J x)) := by
  simp only [roll,Function.iterate_succ_apply]
  congr 3
  simp only [Service.advance,unpair_frame,wrapped,ask,Bool.false_eq_true,ite_false,call]

theorem roll_done (J : B.Budget enc bound) (a : Driver) (x : X) (n : ℕ)
    (v actor : Word) (hs : (present v).length ≤ J.limit (enc x).length)
    (hu : actor.length ≤ bound (J.limit (enc x).length)) :
    roll J a x n ((frame (present v,(wrapped a).resume (actor,absent))).take (cap J x)) = v := by
  have h := frame_short J x _ _ (hs.trans (Nat.le_add_left _ _)) hu
  have resume : (wrapped a).resume (actor,absent) = actor := by
    simp only [wrapped,has_absent,Bool.false_eq_true,ite_false]
  rw [resume,List.take_of_length_le h,roll_fixed n _ h]
  · simp only [Service.result,unpair_frame,Code.system,emit,has_present,ite_true]
    rw [present,right_pair]
  simp only [Service.advance,unpair_frame,Code.system,handle,has_present,ite_true,resume]
  split <;> rfl

theorem Matches.stop (ok : Matches S W z H B x U)
    (s : Scene.State (P z) M) (log : List (Query (User M))) (passed : Bool)
    (hg : DagBound Q (Public.graph s)) (actor : Word)
    (v : Bool ⊕ Request (User M)) (move : a.move actor = command requestCode v) :
    B.system.result (wrapped a) x (frame (live W z H s log passed,actor)) =
      H.result (sender W z) s log passed (.stop (Actor.final v)) := by
  have guess : ((a.move actor).1 && (a.move actor).2.1) = Actor.final v := by
    rw [move]
    cases v <;> rfl
  rw [H.result_stop _ _ _ _ _ hg]
  simp only [Service.result,unpair_frame,wrapped,guess,Code.system,ok.window,ok.queries,ok.phase,
    emit,live,has_live,Bool.false_eq_true,ite_false]
  simp only [active,right_pair,Host.won_value,
    Host.logPart_value]
  simp only [hostWord,left_pair,Host.reportGraph_value]
  cases H.post <;> rfl

variable {τ : Type} {V : Actor.Code (P z) M (bits z) τ} {e : τ → Word}
    {start : Scene.Answer (P z) M (bits z) → Word}

theorem Matches.live_short (ok : Matches S W z H B x U) (J : B.Budget enc bound)
    (acts : Acts a V requestCode start (responseCode S W z) e (Q+1) bound)
    {s : Scene.State (P z) M} {log : List (Query (User M))} {v : τ} (passed : Bool)
    (hs : Good Q U s log) (le : log.length ≤ Q+1)
    (reach : Limited V start (responseCode S W z) (J.limit (enc x).length) log.length v) :
    (frame (live W z H s log passed,e v)).length ≤ cap J x :=
  frame_short J x _ _ ((ok.live_size hs le passed).trans (Nat.le_add_right _ _))
    (acts.size _ _ _ reach le)

set_option maxHeartbeats 650000 in
theorem Matches.drive (ok : Matches S W z H B x U) (J : B.Budget enc bound)
    (acts : Acts a V requestCode start (responseCode S W z) e (Q+1) bound)
    (n : ℕ) {s : Scene.State (P z) M} {log : List (Query (User M))} {v : τ} (passed : Bool)
    (hs : Good Q U s log) (fuel : log.length + n = Q+1)
    (reach : Limited V start (responseCode S W z) (J.limit (enc x).length) log.length v) :
    roll J a x n (frame (live W z H s log passed,e v)) =
      H.result (sender W z) s log passed (V.compile n v) := by
  induction n generalizing s log v passed with
  | zero =>
    have le := Nat.le_of_eq (Nat.add_zero log.length ▸ fuel)
    exact ok.stop s log passed (hs.within.bound le) _ _ (acts.move _ _ reach.reached le)
  | succ n ih =>
    have lt : log.length < Q+1 := by omega
    have mv := acts.move _ _ reach.reached lt.le
    rw [Actor.compile]
    cases action : (V.move v).value with
    | inl b =>
      rw [action] at mv
      rw [roll_fixed _ _ (ok.live_short J acts passed hs lt.le reach)]
      · exact ok.stop s log passed (hs.within.bound lt.le) _ _ mv
      simp only [Service.advance,unpair_frame,wrapped,mv,command,ite_true]
    | inr req =>
      rw [action] at mv
      have room := hs.room.trans_lt (Nat.succ_lt_succ lt)
      have call := ok.call s hs.stable room log passed req
      have lengths := ok.lengths J hs lt passed req
      have actor := acts.size _ _ _ reach lt.le
      rw [roll_ask n _ _ _ mv _ call]
      dsimp only
      rw [H.result_ask]
      dsimp only [change] at lengths ⊢
      cases hit : H.peek s req with
      | some hit' =>
        rw [hit] at lengths
        exact roll_done J a x n _ _ lengths.1 actor
      | none =>
        rw [hit] at lengths
        cases ans : H.response passed s req with
        | none =>
          rw [ans] at lengths
          exact roll_done J a x n _ _ lengths.1 actor
        | some v' =>
          rw [ans] at lengths
          let reply := v'.2
          have short : (responseCode S W z reply).length ≤ J.limit (enc x).length := by
            have t : (present (responseCode S W z reply)).length ≤ J.limit (enc x).length :=
              lengths.2
            simp only [present,TreeStack.size_pair] at t
            omega
          have updated := ok.after hs lt req
          let t := H.I.plain H.k s req
          let next := (V.resume v reply).value
          let log' := log ++ [req.record t]
          have logLen : log'.length = log.length + 1 := by simp [log']
          have live' : Limited V start (responseCode S W z) (J.limit (enc x).length)
              log'.length next := by
            rw [logLen]
            exact .after reach action reply short
          have resume : (wrapped a).resume (e v,present (responseCode S W z reply)) = e next := by
            simp only [wrapped,has_present,ite_true]
            rw [present,right_pair]
            exact acts.resume _ _ reach.reached lt _ action reply
          change roll J a x n ((frame (live W z H t.state log' v'.1,
            (wrapped a).resume (e v,present (responseCode S W z reply)))).take (cap J x)) = _
          rw [resume,List.take_of_length_le (ok.live_short J acts _ updated
            (show log'.length ≤ Q+1 by omega) live')]
          exact ih _ updated (show log'.length + n = Q+1 by omega) live'

theorem Matches.run (ok : Matches S W z H B x U) (J : B.Budget enc bound)
    (acts : Acts a V requestCode start (responseCode S W z) e (Q+1) bound)
    (init : B.boot x = start (.inl (.ready H.I.initial))) :
    Code.run J a x = H.result (sender W z) (none,∅) [] false
      (V.player (Q+1) (.inl (.ready H.I.initial))) := by
  let y : Scene.Answer (P z) M (bits z) := .inl (.ready H.I.initial)
  have reach : Limited V start (responseCode S W z) (J.limit (enc x).length) 0
      (V.boot y).value := .boot y (init ▸ J.start x)
  have first : B.system.initial (wrapped a) x =
      frame (live W z H (none,∅) [] false,e (V.boot y).value) := by
    simp only [Service.initial,Code.system,wrapped,init,acts.boot,ok.members,ok.queries]
    rw [emptyTable_value]
    simp only [live,stateCode,maybeCode,Bool.and_false]
    rfl
  have short := ok.live_short J acts false ok.first (Nat.zero_le _) reach
  change roll J a x (B.q x+1) ((B.system.initial (wrapped a) x).take (cap J x)) = _
  rw [ok.queries,first,List.take_of_length_le short]
  exact ok.drive J acts (Q+1) false ok.first (Nat.zero_add _) reach

end Proofs.BeeKEM.Security.ScalarTransfer.Product.TrialRun.Loop
