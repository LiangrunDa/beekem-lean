module

public import Proofs.BeeKEM.Security.LiveAgreementCommit

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
    {st : Backend U Ω P} {j : Nat} {a : Strategy U (Response U P n)}

variable {p v : Frame U Ω P n} {pre tail : List (Frame U Ω P n)}
    {z : Bits n}

def Returned (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (v : Frame U Ω P n) (z : Bits n) : Prop :=
  ∃ u c raw, D.controller.read v.before.1 u c = some raw ∧
    v.answer.op = (v.before.1.1.index u c).getD 0 ∧
    (D.controller.fetch v.before.1 u c).state = v.answer.state.1 ∧
    ((v.request = .reveal u c ∧ z = f ω.1 v.answer.op raw) ∨
      (v.request = .challenge u c ∧ z = if v.bit then f ω.1 v.answer.op raw else ω.2 v.before.2))

theorem returning (r : Request U) (b : Bool) :
    let ans := (D.derived f).game.call k ω st r (resulting r b)
    ans.reply = .inr (some z) → Returned D f ω ⟨st,r,b,ans⟩ z := by
  cases r with
  | challenge u c =>
    intro ans got
    have eq := (D.derived_challenge f k ω st u c b).symm.trans got
    obtain ⟨raw,read,ret⟩ := Option.map_eq_some_iff.mp (Sum.inr.inj eq)
    have id : ans.op = (D.controller.fetch st.1 u c).op := by cases b <;> rfl
    refine ⟨u,c,raw,read,id,?_,.inr ⟨rfl,?_⟩⟩
    · cases b <;> rfl
    dsimp only
    rw [id]
    exact ret.symm
  | reveal u c =>
    intro ans got
    have eq := (D.derived_reveal f k ω st u c).symm.trans got
    obtain ⟨raw,read,ret⟩ := Option.map_eq_some_iff.mp (Sum.inr.inj eq)
    exact ⟨u,c,raw,read,rfl,rfl,.inl ⟨rfl,ret.symm⟩⟩
  | _ => intro _ got; contradiction

theorem returned (mem : v ∈ journal (D.derived f).game k ω w A)
    (got : v.answer.reply = .inr (some z)) : Returned D f ω v z := by
  unfold journal at mem
  dsimp only at mem
  have eq := frame_eq mem
  rw [eq] at got
  have out := returning (D := D) (f := f) (ω := ω) (k := k) (st := v.before)
    v.request v.bit got
  rw [← eq] at out
  exact out

theorem reading_local (mem : v ∈ journal (D.derived f).game k ω w A)
    (got : v.answer.reply = .inr (some z)) :
    let y := D.sample v.before.1.1
    ∃ u c secret, v.before.1.1.index u c = some v.answer.op ∧ v.answer.op ∈ y.seen ∧
      (u,c) ∉ v.before.1.2 ∧ (u,c) ∈ v.answer.state.1.2 ∧
      (∃ τ, y.ops v.answer.op = .update u τ) ∧ output y v.answer.op = some secret ∧
      ResponseAt D f ω v u c secret z := by
  obtain ⟨u,c,raw,root,op,state,response⟩ := returned mem got
  have hit := (read D v.before.1 u c (.refl _)).symm.trans root
  obtain ⟨fresh,i,τ,secret,idx,old,up,out,enc⟩ := read_event (st := v.before) (.refl _) hit
  have id : v.answer.op = i := op.trans (by rw [idx]; rfl)
  rw [← enc] at response
  exact ⟨u,c,secret,id ▸ idx,id ▸ old,fresh,state ▸ Controller.fetch_used root,
    ⟨τ,id ▸ up⟩,id ▸ out,response⟩

theorem unique_origin (part : journal (D.derived f).game k ω w A = pre ++ v :: tail)
    (got : v.answer.reply = .inr (some z)) : ∃! p, p ∈ pre ∧ ReadFrom D f ω p v z := by
  have mem : v ∈ journal (D.derived f).game k ω w A :=
    part.symm ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨u,c,secret,idx,old,fresh,used,⟨τ,up⟩,out,ret⟩ := reading_local mem got
  obtain ⟨p,⟨issued,⟨d,e,reply,id⟩⟩,unique⟩ := exactly_one part old
  refine ⟨p,⟨issued,?_⟩,?_⟩
  · have first : p ∈ journal (D.derived f).game k ω w A := part.symm ▸ List.mem_append_left _ issued
    unfold journal at first part
    dsimp only at first part
    have step := Data.later_progress (to_frame part issued)
    obtain ⟨sent,_,sender,group,pin,_,root⟩ := (commit first reply).serial.2.2
    have start : p.answer.state.1.1.index e.author d = some e.id := by
      rw [State.index,group]
      exact pin
    have second := step.stable _ _ _ start
    rw [← id] at idx up out
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.before.1.1.unique second idx)
    have prior := (step.extendsSample.op _ sent).symm.trans up
    rw [output,step.extendsSample.output sent] at out
    refine ⟨d,e,sender,secret,reply,group,id,pin,second,fresh,used,⟨τ,?_⟩,root.trans out,ret⟩
    simpa [Data.sample,group] using prior
  rintro p' ⟨member,_,_,_,_,got',_,id',_⟩
  exact unique p' ⟨member,_,_,got',id'⟩

theorem raw_unique_origin (part : journal D.controller.source.game k ω w A = pre ++ v :: tail)
    (got : v.answer.reply = .inr (some z)) : ∃! p, p ∈ pre ∧ ReadFrom D Data.unchanged ω p v z := by
  rw [← D.original] at part
  exact unique_origin part got

theorem ReadFrom.request {author : U} {ctr : Nat}
    (mem : p ∈ journal (D.derived f).game k ω w A)
    (fromSender : ReadFrom D f ω p v z)
    (who : v.request = .challenge author ctr ∨ v.request = .reveal author ctr) :
    p.request = .update author := by
  unfold journal at mem
  dsimp only at mem
  obtain ⟨_,e,sender,_,sent,group,_,_,_,_,_,⟨τ,up⟩,_,ret⟩ := fromSender
  have matchAuthor : e.author = author := by
    rcases ret with ⟨read,_⟩ | ⟨read,_⟩ <;> rcases who with eq | eq <;>
      rw [eq] at read <;> cases read <;> rfl
  rw [(commit mem sent).kind]
  have source : (D.sample p.answer.state.1.1).ops e.id = .update e.author τ := by
    simpa [Data.sample,group] using up
  rw [source,actionRequest,matchAuthor]

end Proofs.BeeKEM.Security.Live.Agreement
