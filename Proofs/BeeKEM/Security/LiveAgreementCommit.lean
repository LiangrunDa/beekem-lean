module

public import Proofs.BeeKEM.Security.LiveAgreementOnce

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
    {st : Backend U Ω P} {j : Nat} {a : Strategy U (Response U P n)}

variable {p v : Frame U Ω P n} {c : Nat} {e : Entry U P}

def actionRequest : Action U P → Request U
  | .add u x _ => .add u x
  | .remove u x => .remove u x
  | .update u _ => .update u

def Commit (D : Data U Ω P n) (s : State U Ω P) (r : Request U)
    (t : State U Ω P) (op c : Nat) (e : Entry U P) : Prop :=
  ∃ (g : Group U P) (a : Action U P) (legal : a.Enabled (g.tree a.author)),
    g.permitted a = true ∧ D.supplied s.seed g.rank a ∧ s.group = some g ∧
    r = actionRequest a ∧ t = ⟨s.seed,some (g.publish a legal)⟩ ∧
    op = g.rank ∧ c = g.count a.author + 1 ∧ e = (g.publish a legal).entry g.rank

theorem commit_issue (D : Data U Ω P n) (seed : Ω) (g : Group U P) (a : Action U P)
    (src : D.supplied seed g.rank a)
    (made : ∀ b : Answer (State U Ω P) (Reply U P), b.op = g.rank →
      Published g.rank ((actionRequest a).record b) (a.send g.whole.keys (g.tree a.author))) :
    let ans := (D.issue (actionRequest a) seed g a src made).answer
    ans.reply = .published c e →
      Commit D ⟨seed,some g⟩ (actionRequest a) ans.state ans.op c e := by
  unfold Data.issue
  split
  · rename_i permit
    intro ans got
    obtain ⟨rfl,rfl⟩ := Reply.published.inj got
    exact ⟨g,a,((g.permitted_iff a).mp permit).1,permit,src,rfl,rfl,rfl,rfl,rfl,rfl⟩
  intro _ got
  contradiction

theorem commit_transition (D : Data U Ω P n) (k : Nat) (s : State U Ω P) (r : Request U) :
    let ans := (D.transition k s r).answer
    ans.reply = .published c e → Commit D s r ans.state ans.op c e := by
  rcases s with ⟨seed, _ | g⟩
  · cases r with
    | create _ xs => cases xs <;> intro _ got <;> contradiction
    | _ => intro _ got; contradiction
  cases r with
  | create _ xs => cases xs <;> intro _ got <;> contradiction
  | add u x => rw [Data.transition]; exact commit_issue D seed g (.add u x (D.initial seed x)) _ _
  | remove u x => rw [Data.transition]; exact commit_issue D seed g (.remove u x) _ _
  | update u => rw [Data.transition]; exact commit_issue D seed g (.update u (D.tape seed u g.rank)) _ _
  | deliver u c x =>
    rw [Data.transition]
    unfold Data.deliver
    split
    · intro _ got; contradiction
    split <;> intro _ got <;> contradiction
  | _ => intro _ got; contradiction

theorem commit_call (r : Request U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    ans.reply = .inl (.published c e) →
      Commit D st.1.1 r ans.state.1.1 ans.op c e := by
  cases r with
  | challenge u c => cases b <;> intro _ got <;> contradiction
  | reveal _ _ => intro _ got; contradiction
  | _ =>
    intro _ got
    apply commit_transition
    exact Sum.inl.inj got

theorem frame_eq (mem : v ∈ frames G k ω w j st a) :
    v.answer = G.call k ω v.before v.request (resulting v.request v.bit) := by
  induction a generalizing j st with
  | stop => contradiction
  | ask r next ih =>
    rw [frames] at mem
    rcases List.mem_cons.mp mem with eq | rest
    · subst v
      rfl
    exact ih _ rest

theorem commit (mem : v ∈ frames (D.derived f).game k ω w j st a)
    (got : v.answer.reply = .inl (.published c e)) :
    Commit D v.before.1.1 v.request v.answer.state.1.1 v.answer.op c e := by
  rw [frame_eq mem] at got ⊢
  exact commit_call _ _ got

variable {s t : State U Ω P} {r : Request U}

theorem Commit.serial (ok : Commit D s r t i c e) :
    e.id = s.rank ∧ i = e.id ∧ Posted (D.sample t) t c e := by
  obtain ⟨g,a,legal,_,_,old,rfl,rfl,rfl,rfl,rfl⟩ := ok
  refine ⟨?_,rfl,posted _ a legal (.refl _)⟩
  rw [State.rank,old]
  rfl

theorem Commit.kind (ok : Commit D s r t i c e) :
    r = actionRequest ((D.sample t).ops e.id) := by
  obtain ⟨g,a,legal,_,_,_,rfl,rfl,rfl,rfl,rfl⟩ := ok
  change actionRequest a = actionRequest (g.actions a g.rank)
  rw [g.actions_new]

theorem ordered_frames :
    (frames (D.derived f).game k ω w j st a).Pairwise
      (fun u v ↦ D.Progress u.answer.state.1.1 v.before.1.1) := by
  induction a generalizing st j with
  | stop => exact .nil
  | ask r next ih =>
    rw [frames,List.pairwise_cons]
    exact ⟨fun _ mem ↦ Data.later_progress (at_frame mem),ih _⟩

theorem emitted_before {p v : Frame U Ω P n} {l : Nat}
    (left : p ∈ journal (D.derived f).game k ω w A)
    (right : v ∈ journal (D.derived f).game k ω w A)
    (past : D.Progress p.answer.state.1.1 v.before.1.1)
    (first : Emitted i p.answer.reply) (second : Emitted l v.answer.reply) : i < l := by
  obtain ⟨_,_,got,rfl⟩ := first
  obtain ⟨_,_,got',rfl⟩ := second
  unfold journal at left right
  dsimp only at left right
  have posted := (commit left got).serial.2.2.1
  have fixed := (commit right got').serial.1
  exact ((D.present _ _ posted).2.trans_le past.grows).trans_eq fixed.symm

theorem one_publication (left : p ∈ journal (D.derived f).game k ω w A)
    (right : v ∈ journal (D.derived f).game k ω w A)
    (first : Emitted i p.answer.reply) (second : Emitted i v.answer.reply) : p = v := by
  have chain : (journal (D.derived f).game k ω w A).Pairwise
      (fun u v ↦ D.Progress u.answer.state.1.1 v.before.1.1) := ordered_frames
  obtain ⟨l,rfl⟩ := List.mem_iff_get.mp left
  obtain ⟨r,rfl⟩ := List.mem_iff_get.mp right
  rcases lt_trichotomy l r with lt | eq | gt
  · exact False.elim (lt_irrefl i (emitted_before (List.get_mem _ _) (List.get_mem _ _)
      (chain.rel_get_of_lt lt) first second))
  · rw [eq]
  exact False.elim (lt_irrefl i (emitted_before (List.get_mem _ _) (List.get_mem _ _)
    (chain.rel_get_of_lt gt) second first))

variable {pre tail : List (Frame U Ω P n)}

theorem exactly_one (part : journal (D.derived f).game k ω w A = pre ++ v :: tail)
    (seen : i ∈ (D.sample v.before.1.1).seen) :
    ∃! p, p ∈ pre ∧ Emitted i p.answer.reply := by
  obtain ⟨p,mem,sent⟩ := earlier part seen
  refine ⟨p,⟨mem,sent⟩,?_⟩
  rintro p' ⟨old,sent'⟩
  exact one_publication (part.symm ▸ List.mem_append_left _ old)
    (part.symm ▸ List.mem_append_left _ mem) sent' sent

theorem unique_receipt (ok : Sound D f (D.derived f).game k ω w A)
    (part : journal (D.derived f).game k ω w A = pre ++ v :: tail)
    (got : v.answer.reply = .inl (.delivered i)) :
    ∃! p, p ∈ pre ∧ Corresponds k i p v := by
  obtain ⟨p,mem,sent⟩ := receipt ok part got
  refine ⟨p,⟨mem,sent⟩,?_⟩
  rintro p' ⟨old,_,_,_,reply',id',_⟩
  obtain ⟨_,_,_,reply,id,_⟩ := sent
  exact one_publication (part.symm ▸ List.mem_append_left _ old)
    (part.symm ▸ List.mem_append_left _ mem) ⟨_,_,reply',id'⟩ ⟨_,_,reply,id⟩

theorem raw_unique_receipt (ok : Sound D Data.unchanged D.controller.source.game k ω w A)
    (part : journal D.controller.source.game k ω w A = pre ++ v :: tail)
    (got : v.answer.reply = .inl (.delivered i)) :
    ∃! p, p ∈ pre ∧ Corresponds k i p v := by
  rw [← D.original] at ok part
  exact unique_receipt ok part got

end Proofs.BeeKEM.Security.Live.Agreement
