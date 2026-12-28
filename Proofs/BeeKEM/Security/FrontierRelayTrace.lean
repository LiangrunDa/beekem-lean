module

public import Proofs.BeeKEM.Security.FrontierRelayPublish
public import Proofs.BeeKEM.Security.FrontierRelayReceive

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier.Relay

open Finset IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n d : Nat}

private def good (s : Live.State U Ω P) (d : Nat) :=
  s.group.elim True fun g ↦ ∃ R : View, R.card ≤ d ∧ Ready g R

private def spent : Request U → Nat
  | .deliver .. => 1
  | _ => 0

variable (D : Data U Ω P n)

private theorem step (k : Nat) {s : Live.State U Ω P} (r : Request U)
    (old : good s d) : good (D.transition k s r).answer.state (d + spent r) := by
  rcases s with ⟨seed,_|g⟩
  · cases r with
    | create u others =>
      cases others
      · exact ⟨∅,Nat.zero_le _,fun _ _ _ _ last ↦ (notMem_empty _ last.1).elim,
          fun _ hj ↦ (notMem_empty _ hj).elim⟩
      · exact trivial
    | _ => exact trivial
  obtain ⟨R,size,yes⟩ := old
  cases r with
  | create _ others => cases others <;> exact ⟨R,size,yes⟩
  | deliver a c x =>
    erw [Data.transition,Data.deliver]
    split
    · exact ⟨R,size.trans (Nat.le_succ _),yes⟩
    split
    · rename_i e idx ok
      obtain ⟨R',le,now⟩ := receive yes x _ (Group.index_sound idx).1
      exact ⟨R',le.trans (Nat.succ_le_succ size),now⟩
    exact ⟨R,size.trans (Nat.le_succ _),yes⟩
  | add | remove | update =>
    erw [Data.transition,Data.issue]
    split
    · exact ⟨R,size,publish yes _ _⟩
    · exact ⟨R,size,yes⟩
  | _ => exact ⟨R,size,yes⟩

private theorem execute (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (j : Nat) (st : Archive.Machine U Ω P) (a : Strategy U (Archive.Response U P n))
    (old : good st.1.1 d) :
    good (D.controller.source.game.finish k ω w j st a).1.1
      (d + (D.controller.source.game.execute k ω w j st a).log.countP delivery) := by
  induction a generalizing j st d with
  | stop => exact old
  | ask r next ih =>
    let ans := Archive.answerAt D k ω w j st r
    let tail := D.controller.source.game.execute k ω w (j+r.cost) ans.state (next ans.reply)
    have count : (D.controller.source.game.execute k ω w j st (.ask r next)).log.countP delivery =
        tail.log.countP delivery + spent r := by
      change (r.record ans :: tail.log).countP delivery = _
      rw [List.countP_cons]
      cases r <;> rfl
    have same : ans.state.1.1 = (D.transition k st.1.1 r).answer.state := by
      unfold ans Archive.answerAt
      cases r with
      | challenge => cases w j <;> rfl
      | _ => rfl
    have now : good ans.state.1.1 (d + spent r) := same.symm ▸ step D k r old
    rw [count,add_comm _ (spent r),← add_assoc]
    exact ih ans.reply _ _ now

private theorem trace (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (B : Game.Player U (Archive.Response U P n)) :
    ∃ R : View, R.card ≤ (D.controller.source.game.run B k w ω).log.countP delivery ∧
      Published (D.controller.final B k w ω) R := by
  let start := D.controller.source.game.init k ω
  let last := (D.controller.source.game.finish k ω w 0 start.1 (B start.2)).1.1
  let qs := (D.controller.source.game.run B k w ω).log
  have result : good last (0 + qs.countP delivery) :=
    execute D k ω w 0 start.1 (B start.2) trivial
  rw [zero_add] at result
  change ∃ R : View, R.card ≤ qs.countP delivery ∧ Published (D.sample last) R
  rcases last with ⟨_,_|g⟩
  · exact ⟨∅,Nat.zero_le _,fun _ hi ↦ (notMem_empty _ hi).elim⟩
  obtain ⟨R,size,_,ok⟩ := result
  exact ⟨R,size,ok⟩

theorem history {m q h k : Nat} {p : 0 < h} {t : Transcript (User m)}
    (run : Replay.RealLog q p k t) :
    ∃ (P : Suite) (v : BeeKEM.Sample (User m) P) (R : View),
      Roster.Aligned v t.dag t.log ∧ R.card ≤ t.log.countP delivery ∧ Published v R := by
  cases run with
  | mk K e f x y w B _ _ _ =>
    let D := generate m q h p K e
    refine ⟨_,D.derivedFinal f B k w (x,y),?_⟩
    have logs := Roster.aligned_derived D k (x,y) w B f
    simp only [Public.visible,Data.adapt_run,Data.adapt_final] at logs ⊢
    obtain ⟨R,size,ok⟩ := trace D k (x,y) w (D.adapt f k x w B)
    exact ⟨R,logs,size,ok⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Frontier.Relay
