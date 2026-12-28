module

public import Proofs.BeeKEMVariants.D1.Operation.Path

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Play
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster Stage Controller Replay
open Live.Wide.Select.Meter (Actor)
open Preload

variable {Q M : ℕ} {P S W A : Type}
    {q : Fin Q} {s : Public Q M P W} {r : Request (Fin M)}

variable (z : Trace Q M P S W A) (bad : Public Q M P W → Bool)
    (w : ℕ → Bool) (clock : Fin Q → W)

def Follows (n : ℕ) : Prop :=
  ∀ (j : Fin Q), n ≤ j.val → ∀ (req : Request (Fin M)), z.cmd j = .inr req →
    (view z j.val).idx.state.log.length = j.val ∧
      current z bad j req = call (instanceOf z bad) clock (view z j.val) req
        (challengeBit req (w (challengeCount (view z j.val).idx.state.log)))

def Aligned (n t : ℕ) : Prop :=
  Along (offer z) (supply (instanceOf z bad) w clock)
    (diagram (instanceOf z bad) (view z n)
      ((D1Port.asActor z.client).compile t (state z n)))

theorem aligned_next (hit : z.cmd q = .inr r) (t : ℕ)
    (time : (view z q.val).idx.state.log.length = q.val)
    (al : Aligned z bad w clock q.val (t+1)) :
    current z bad q r = call (instanceOf z bad) clock (view z q.val) r
      (challengeBit r (w (challengeCount (view z q.val).idx.state.log))) ∧
    Aligned z bad w clock (q.val+1) t := by
  unfold Aligned at al ⊢
  rw [Actor.compile] at al
  have move := (old_move z q).trans hit
  rw [show ((D1Port.asActor z.client).move (state z q.val)).value = .inr r from move] at al
  dsimp only at al
  obtain ⟨eq,rest⟩ := al.responds time
  constructor
  · unfold current
    rw [eq,respond_supply _ time w clock]
  · rw [resume z bad hit,← current_next z bad hit]
    exact rest

theorem follows_of_aligned (n t : ℕ) (enough : n + t = Q)
    (time : (view z n).idx.state.log.length = n)
    (al : Aligned z bad w clock n t) : Follows z bad w clock n := by
  induction t generalizing n with
  | zero =>
    intro j hj
    have lt := j.isLt
    omega
  | succ t ih =>
    let i : Fin Q := ⟨n,by omega⟩
    change Follows z bad w clock i.val
    cases hit : z.cmd i with
    | inl b =>
      intro j hj req yes
      have stop := (old_move z i).trans hit
      have eq := (stopped z stop j.val hj j.isLt.le).1
      rw [← old_move,eq,stop] at yes
      contradiction
    | inr req =>
      obtain ⟨here,later⟩ := aligned_next z bad w clock hit t time al
      have size : (view z (i.val+1)).idx.state.log.length = i.val+1 := by
        rw [asked z bad hit,List.length_append,time]
        rfl
      intro j hj cmd act
      rcases Nat.eq_or_lt_of_le hj with same | lt
      · obtain rfl : i = j := Fin.ext same
        obtain rfl := Sum.inr.inj (hit.symm.trans act)
        exact ⟨time,here⟩
      exact ih (i.val+1) (by dsimp [i]; omega) size later j lt _ act

end BeeKEMVariants.Dynamic.Play
end
