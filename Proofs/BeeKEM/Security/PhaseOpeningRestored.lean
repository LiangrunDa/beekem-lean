module

public import Proofs.BeeKEM.Security.PhaseOpeningRestart
public import Proofs.BeeKEM.Security.PhaseOpeningCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Opening

open Wide Wide.Select

variable {m q k c e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

open IdealSecret SingleChallenge Archive

variable {U Ω : Type} {P : Suite} {n : Nat} {B : Archive.Book U} {u : U}
    [DecidableEq U]

def Restored (u : U) (B : Archive.Book U) (st : State U Ω P) (log : List (Query U)) : Prop :=
  ∃ pre e post, log = pre ++ Query.update u e :: post ∧ 0 < e ∧
    (∀ b, Note.invite b ∉ pre.map note) ∧
    (∀ b, Note.compromise b ∈ pre.map note → b = u) ∧ Suffix B st log post

variable (D : Data U Ω P n) (k : Nat) (ω : Coins Ω (Bits n)) (w : Nat → Bool)
    (j : Nat) (st : Archive.Machine U Ω P)

theorem response (r : Request U) :
    let ans := answerAt D k ω w j st r
    label r ans.reply = note (r.record ans) := by
  have tag := (label_eq (Diary.book st.1.1) r
    ((D.derived (fun _ _ z ↦ z)).game.call k ω st r
      (if r.cost = 0 then none else some (w j))).reply).trans
      (congrArg note (Diary.step D k r (fun _ _ z ↦ z) ω st (w j)).2)
  cases r with
  | add | update => exact tag
  | _ => rfl

theorem Resumes.log {a : Strategy U (Response U P n)}
    (ok : Resumes u B a) (valid : B.Valid st.1.1) :
    let t := D.controller.source.game.execute k ω w j st a
    t.guess = true → Restored u B st.1.1 t.log := by
  induction a generalizing B j st with
  | stop b =>
    intro _ yes
    exact Bool.noConfusion ((show b = false from ok).symm.trans yes)
  | ask r next ih =>
    let ans := answerAt D k ω w j st r
    let tail := D.controller.source.game.execute k ω w (j+r.cost) ans.state (next ans.reply)
    intro t yes
    have after := valid.step D k ω w j st r
    have step := ok ans.reply
    have tag : label r ans.reply = note (r.record ans) := response D k ω w j st r
    rw [tag] at step
    change Restored u B st.1.1 (r.record ans :: tail.log)
    rcases step with ⟨activated,rule⟩ | ⟨closed,only,more⟩
    · obtain ⟨e,pos,eq⟩ := updated activated
      exact ⟨[],e,tail.log,by simp [eq],pos,by simp,by simp,
        Suffix.step D k ω w j st r (Suffix.endgame D k ω w (j+r.cost) ans.state rule after)⟩
    obtain ⟨pre,e,post,eq,pos,first,own,pending⟩ := ih ans.reply _ _ more after yes
    refine ⟨r.record ans :: pre,e,post,?_,pos,?_,?_,
      Suffix.step D k ω w j st r pending⟩
    · exact congrArg (r.record ans :: ·) eq
    · intro b h
      exact (List.mem_cons.mp h).elim (fun hit ↦ closed b hit.symm) (first b)
    · intro b h
      exact (List.mem_cons.mp h).elim (fun hit ↦ only b hit.symm) (own b)

open Wide.Select.Common.Pack

theorem Restored.boundary {B : Book (User m)} {st : State (User m) Ω P} {ctr : Nat}
    (ok : Restored x B st qs) (order : Serial 1 qs) (early : qs.Pairwise Earlier)
    (asked : Query.challenge a ctr c ∈ qs) (positive : 0 < c) : ∃ e, Boundary qs x e c := by
  obtain ⟨pre,e,post,rfl,pos,first,only,tail⟩ := ok
  have stayed : Note.invite x ∉ post.map note := by
    intro h
    obtain ⟨r,mem,tag⟩ := List.mem_map.mp h
    cases r with
    | add u b j =>
      cases j with
      | zero => contradiction
      | succ j =>
        obtain rfl := Note.invite.inj tag
        have low := tail.order u b _ _ mem (by simp) pos
        rw [List.append_cons] at order
        obtain ⟨d,_,le,gt⟩ := Passing.separate order
        have small : e ≤ d := le (.update b e) (by simp)
        exact (gt _ mem (Nat.succ_pos _)).not_ge (low.le.trans small)
    | update _ j => cases j <;> contradiction
    | _ => contradiction
  obtain ⟨earlyAdd,lateAdd⟩ := start_closed order first stayed
  refine ⟨e,pos,by simp,earlyAdd,lateAdd,?_⟩
  intro b s leak
  rcases List.mem_append.mp leak with before | after
  · exact .inr ⟨only b (List.mem_map.mpr ⟨_,before,rfl⟩),
      (List.pairwise_append.mp early).2.2 _ before _ List.mem_cons_self _ _ rfl pos⟩
  refine .inl ⟨tail.known _ _ _ asked positive _ _
    ((List.mem_cons.mp after).resolve_left (by simp)),?_⟩
  intro y j l _ _ add up late
  by_cases pp : 0 < j
  · rcases List.mem_append.mp add with old | recent
    · exact (first b (List.mem_map.mpr ⟨_,old,invite pp⟩)).elim
    exact tail.order _ _ _ _ ((List.mem_cons.mp recent).resolve_left (by simp)) up
      (positive.trans late)
  omega

end Opening
end Proofs.BeeKEM.Security.Live.Phase
