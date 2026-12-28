module

public import Proofs.BeeKEM.Security.SelectLevelsUncachedPersonal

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

theorem supplies {s t : Live.State U Ω P} {r : Request U} {i d : Nat} {e : Entry U P}
    (post : Commit D s r t i d e) (key : e.msg.fresh = some (x,p)) :
    p = D.initial t.seed x ∨
      r = .update x ∧ 0 < e.id ∧ p = (D.tape t.seed x e.id).key 0 := by
  obtain ⟨g,a,legal,_,src,_,rfl,rfl,rfl,rfl,rfl⟩ := post
  rw [g.publish_entry] at key ⊢
  cases a with
  | add y z pk =>
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj
      (show some (z,pk) = some (x,p) from key))
    exact .inl src
  | remove => contradiction
  | update y τ =>
    have eq : some (y,τ.key 0) = some (x,p) := by
      simpa [Action.send,Message.fresh] using key
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
    exact .inr ⟨rfl,Nat.succ_pos _,congrArg (fun t : Tape P ↦ t.key 0) src⟩

theorem uncollected
    (part : journal (D.derived f).game k ω w A = pre ++ v :: tail)
    (none : ∀ u ∈ pre, ¬ Collected c p u)
    {i : Nat} (seen : i ∈ (D.sample v.before.1.1).seen)
    (key : ((D.sample v.before.1.1).net.msg i).fresh = some (x,p)) :
    p = D.initial ω.1 x ∨
      Query.update x i ∈ pre.map Frame.log ∧ 0 < i ∧ i ≤ c ∧ p = (D.tape ω.1 x i).key 0 := by
  obtain ⟨u,old,d,e,sent,id⟩ := Agreement.earlier part seen
  have present : u ∈ journal (D.derived f).game k ω w A :=
    part.symm ▸ List.mem_append_left _ old
  unfold journal at present
  dsimp only at present
  have post := Agreement.commit present sent
  have ext := (prefix_state part).later u old
  have seed : u.answer.state.1.1.seed = ω.1 :=
    ext.seed.symm.trans (prefix_state part).progress.seed
  obtain ⟨_,op,emitted,entryEq,_⟩ := post.serial
  have msg : e.msg = (D.sample u.answer.state.1.1).net.msg e.id :=
    congrArg Entry.msg entryEq
  have here : e.msg.fresh = some (x,p) := by
    rw [msg,← (ext.extendsSample.retained _ emitted).2,id]
    exact key
  have source := supplies post here
  rw [seed,id] at source
  rcases source with init|⟨req,pos,eq⟩
  · exact .inl init
  refine .inr ⟨List.mem_map.mpr ⟨u,old,?_⟩,pos,?_,eq⟩
  · rw [Frame.log,req,Request.record,op,id]
  by_contra! late
  apply none u old
  refine ⟨x,?_⟩
  rw [req,sent,Collect.probe,id,ite_eq_left late,here]
  rfl

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Uncached
