module

public import Proofs.BeeKEMVariants.D1.Play.Extract
public import Proofs.BeeKEMVariants.D1.Play.Law

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

variable (z : Trace Q M P S W A) (bad : Public Q M P W → Bool)

theorem stopped {b : Bool} {n : ℕ} (hit : z.client.move (state z n) = .inl b)
    (i : ℕ) (le : n ≤ i) (last : i ≤ Q) :
    state z i = state z n ∧ (view z i).idx.state = (view z n).idx.state := by
  induction le with
  | refl => exact ⟨rfl,rfl⟩
  | @step m _ ih =>
    obtain ⟨hs,hd⟩ := ih (Nat.le_of_succ_le last)
    have eq : z.cmd ⟨m,last⟩ = .inl b := by rw [← old_move]; exact (congrArg _ hs).trans hit
    have pair := freeze z eq
    exact ⟨pair.1.trans hs,pair.2.trans hd⟩

def Good := ∀ n ≤ Q, bad (view z n) = false

structure Result (n : ℕ) (t : Transcript (Fin M)) : Prop where
  log : (view z n).idx.state.log ++ t.log = (view z Q).idx.state.log
  graph : t.dag = (view z Q).idx.state.hist.dag
  guess : t.guess = output z Q
  safe : t.autoWin = false

def tail (n t : ℕ) :=
  (diagram (instanceOf z bad) (view z n)
    ((D1Port.asActor z.client).compile t (state z n))).run (offer z)

theorem base_case :
    Result z Q (tail z bad Q 0) := by
  simp only [tail,Actor.compile,diagram,Preload.Tree.run,D1Port.asActor]
  refine ⟨List.append_nil _,rfl,?_,rfl⟩
  unfold output
  cases z.client.move (state z Q) <;> rfl

theorem finish {b : Bool} (hit : z.cmd q = .inl b) (t : ℕ) :
    Result z q.val (tail z bad q.val (t+1)) := by
  have stop := (old_move z q).trans hit
  obtain ⟨hs,hd⟩ := stopped z stop Q q.isLt.le le_rfl
  simp only [tail,Actor.compile,D1Port.asActor,stop,diagram,Preload.Tree.run]
  refine ⟨by rw [List.append_nil,hd],by rw [hd],?_,rfl⟩
  rw [output,hs,stop]
  rfl

theorem ask (hit : z.cmd q = .inr r) (t : ℕ)
    (time : (view z q.val).idx.state.log.length = q.val) :
    tail z bad q.val (t+1) = (tail z bad (q.val+1) t).record r (current z bad q r) := by
  have move := (old_move z q).trans hit
  rw [tail,Actor.compile]
  rw [show ((D1Port.asActor z.client).move (state z q.val)).value = .inr r from move]
  dsimp only
  rw [diagram_run _ _ q time]
  change ((diagram (instanceOf z bad) (current z bad q r).state ((D1Port.asActor z.client).compile t
    (z.client.react (state z q.val) (current z bad q r).reply))).run (offer z)).record r (current z bad q r) = _
  rw [current_next z bad hit,← resume z bad hit]
  rfl

theorem asked (hit : z.cmd q = .inr r) :
    (view z (q.val+1)).idx.state.log =
      (view z q.val).idx.state.log ++ [r.record (current z bad q r)] := by
  rw [← current_next z bad hit]
  exact respond_log _ _

theorem complete (ok : Good z bad) (n t : ℕ) (enough : n+t = Q)
    (time : (view z n).idx.state.log.length = n) : Result z n (tail z bad n t) := by
  induction t generalizing n with
  | zero =>
    rw [Nat.add_zero] at enough
    rw [enough]
    exact base_case z bad
  | succ t ih =>
    let j : Fin Q := ⟨n,by omega⟩
    change Result z j.val (tail z bad j.val _)
    cases hit : z.cmd j with
    | inl bit => exact finish z bad hit t
    | inr req =>
      rw [ask z bad hit t time]
      have logged := asked z bad hit
      have after := ih (j.val+1) (by dsimp [j]; omega)
        (by rw [logged,List.length_append,time]; rfl)
      refine ⟨?_,after.graph,after.guess,?_⟩
      · have h := after.log
        rw [logged,List.append_assoc] at h
        exact h
      · simp only [Transcript.record,current_bad z bad hit,ok _ j.isLt,after.safe,Bool.false_or]

def player (c : Client M P S W A) (Q : ℕ) := (D1Port.asActor c).player Q

def report := (root (instanceOf z bad) z.anchor (player z.client Q)).run (offer z)

theorem record (ok : Good z bad) : Result z 0 (report z bad) := by
  have start : view z 0 = Public.init z.anchor := by rw [view,z.start]; rfl
  have st : state z 0 = z.client.init := by rw [state,z.start]; rfl
  have init : (view z 0).idx.state.log = [] := by rw [start]; rfl
  have got := complete z bad ok 0 Q (Nat.zero_add Q) (by rw [init]; rfl)
  unfold tail at got
  rw [start,st] at got
  exact got

theorem accepted (ok : Good z bad) :
    Game.Accept z.k true (report z bad) ↔ z.machine.accept (z.step Q).value.app := by
  have h := record z bad ok
  have log := h.log
  have nil : (view z 0).idx.state.log = [] := by rw [view,z.start]; rfl
  rw [nil,List.nil_append] at log
  rw [Game.Accept,h.graph,h.guess,log,← Ledger.check_iff]
  change _ ↔ (output z Q && Ledger.check (view z Q).idx.state z.k)
  rw [Bool.and_eq_true]
  exact and_comm

open Classical in
theorem verdict (ok : Good z bad) :
    (if Game.Accept z.k true (report z bad) then (1 : ℝ) else 0) =
      Vault.verdict z.machine z.t z.ideal z.π z.lane := by
  simp only [accepted z bad ok]
  rfl

end BeeKEMVariants.Dynamic.Play
