module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedCapture

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

variable {D : Data U Ω P n} {f : Transform Ω n} {k c : Nat}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Veil.Player U P n}
    {v u : Frame U Ω P n} {pre tail : List (Frame U Ω P n)}
    {x : U} {p : P.PK}

theorem probe_update (D : Data U Ω P n) (c k : Nat) (s : Live.State U Ω P) (x : U) :
    let a := (D.transition k s (.update x)).answer
    Collect.probe (n := n) c (.update x) (.inl a.reply) =
      if c < a.op then some (x,(D.tape s.seed x a.op).key 0) else none := by
  rcases s with ⟨seed,_|g⟩
  · exact (ite_eq_right (Nat.not_lt_zero c)).symm
  rw [Data.transition]
  unfold Data.issue
  split
  · rename_i permit
    let r := Action.update x (D.tape seed x g.rank)
    let legal : r.Enabled (g.tree r.author) := ((g.permitted_iff r).mp permit).1
    change Collect.probe (n := n) c (.update x)
      (.inl (.published (g.count r.author + 1) ((g.publish r legal).entry g.rank))) = _
    rw [g.publish_entry]
    simp only [Collect.probe,r,Action.send,Message.fresh,Tree.plan_personal,Option.map_some]
  exact (ite_eq_right (Nat.not_lt_zero c)).symm

theorem collected_iff (mem : v ∈ journal (D.derived f).game k ω w A) :
    Collected c p v ↔
      ∃ x i, v.log = .update x i ∧ c < i ∧ p = (D.tape ω.1 x i).key 0 := by
  unfold journal at mem
  dsimp only at mem
  have seed : v.before.1.1.seed = ω.1 := (Data.later_progress (at_frame mem)).seed
  unfold Collected Frame.log
  rw [frame_eq mem]
  cases v.request with
  | update x =>
    let a := (D.transition k v.before.1.1 (.update x)).answer
    change (∃ u, Collect.probe (n := n) c (.update x) (.inl a.reply) = some (u,p)) ↔
      ∃ y i, Query.update x a.op = .update y i ∧ c < i ∧ p = (D.tape ω.1 y i).key 0
    have eq := probe_update D c k v.before.1.1 x
    dsimp only at eq
    rw [eq]
    conv => lhs; enter [1,u]; rw [seed]
    simp [a,eq_comm]
  | _ => simp [Collect.probe,Request.record]

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
