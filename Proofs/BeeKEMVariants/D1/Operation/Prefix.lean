module

public import Proofs.BeeKEMVariants.D1.Operation.Realizes

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)
open Preload

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

def prefixRun (e : Setup Q M P S W) (x : Fin M) (c : Client M P S W A)
    (w : ℕ → Bool) (clock : Fin Q → W) : ℕ → Public Q M P W × A
  | 0 => (Public.init x,c.init)
  | n+1 =>
    let old := prefixRun e x c w clock n
    match c.move old.2 with
    | .inl _ => old
    | .inr r =>
      let y := call e clock old.1 r (challengeBit r (w (challengeCount old.1.idx.state.log)))
      (y.state,c.react old.2 y.reply)

variable (tr : Trace Q M P S W A) (bad : Public Q M P W → Bool)
    {w : ℕ → Bool} {clock : Fin Q → W}

theorem unsent (n : ℕ) (j : Fin Q) (le : n ≤ j.val) :
    (view tr n).idx.sent j = false := by
  induction n with
  | zero => rw [view,tr.start]; rfl
  | succ n ih =>
    let i : Fin Q := ⟨n,by omega⟩
    change (view tr (i.val+1)).idx.sent j = _
    rw [next_view,← old_view]
    have ne : j ≠ i := by intro eq; rw [eq] at le; exact Nat.not_succ_le_self _ le
    change Function.update (view tr i.val).idx.sent i _ j = false
    rw [Function.update_of_ne ne]
    exact ih (Nat.le_of_succ_le le)

theorem stop_view {b : Bool} (hit : tr.cmd q = .inl b) :
    view tr (q.val+1) = view tr q.val := by
  rw [next_view,← old_view,hit]
  have unmoved : Function.update (view tr q.val).idx.sent q false = (view tr q.val).idx.sent := by
    rw [← unsent tr q.val q le_rfl,Function.update_eq_self]
  simp only [Public.next,Index.next,Index.event,Index.plan,Index.amend,Option.isSome_none,
    Bool.false_eq_true,↓reduceIte,unmoved]

theorem follows_prefix (valid : Follows tr bad w clock 0) (n : ℕ) (le : n ≤ Q) :
    prefixRun (instanceOf tr bad) tr.anchor tr.client w clock n = (view tr n,state tr n) := by
  induction n with
  | zero =>
    rw [prefixRun,view,state,tr.start]
    rfl
  | succ n ih =>
    let j : Fin Q := ⟨n,le⟩
    rw [prefixRun,ih (Nat.le_of_succ_le le)]
    change (match tr.client.move (state tr j.val) with
      | .inl _ => (view tr j.val,state tr j.val)
      | .inr req =>
        let y := call (instanceOf tr bad) clock (view tr j.val) req
          (challengeBit req (w (challengeCount (view tr j.val).idx.state.log)))
        (y.state,tr.client.react (state tr j.val) y.reply)) = _
    rw [old_move]
    cases hit : tr.cmd j with
    | inl bit => exact Prod.ext (stop_view tr hit).symm (freeze tr hit).1.symm
    | inr req =>
      have now := (valid j (Nat.zero_le _) req hit).2
      dsimp only
      rw [← now,current_next tr bad hit,← resume tr bad hit]

end BeeKEMVariants.Dynamic.Play
end
