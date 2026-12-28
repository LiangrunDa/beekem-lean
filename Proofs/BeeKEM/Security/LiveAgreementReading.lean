module

public import Proofs.BeeKEM.Security.LiveAgreementReceipt

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
    {st : Backend U Ω P} {j : Nat} {a : Strategy U (Response U P n)}

variable {v p : Frame U Ω P n} {pre tail : List (Frame U Ω P n)} {z : Bits n}

theorem read_event (ext : Extends (D.sample st.1.1) y) {u : U} {c : Nat} {raw : Bits n}
    (hit : reading D y st.1 u c = some raw) :
    (u,c) ∉ st.1.2 ∧ ∃ i τ secret,
      st.1.1.index u c = some i ∧ i ∈ (D.sample st.1.1).seen ∧
      y.ops i = .update u τ ∧ output y i = some secret ∧ D.encode secret = raw := by
  have found : D.controller.read st.1 u c = some raw := (read D st.1 u c ext).trans hit
  obtain ⟨fresh,i,t,idx,old,up,code⟩ := Controller.read_iff.mp found
  refine ⟨fresh,i,t,_,idx,old,(ext.op i old).trans up,?_,code⟩
  change (D.sample st.1.1).ops i = .update u t at up
  rw [output,ext.output old,up]
  rfl

def ResponseAt (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (v : Frame U Ω P n) (u : U) (c : Nat) (secret : P.SK) (z : Bits n) : Prop :=
  (v.request = .reveal u c ∧ z = f ω.1 v.answer.op (D.encode secret)) ∨
  (v.request = .challenge u c ∧
    z = if v.bit then f ω.1 v.answer.op (D.encode secret) else ω.2 v.before.2)

theorem read_frame (ok : Step D f k ω v.before v.bit v.request y v.answer)
    (got : v.answer.reply = .inr (some z)) :
    ∃ u c secret, v.before.1.1.index u c = some v.answer.op ∧
      v.answer.op ∈ (D.sample v.before.1.1).seen ∧
      (u,c) ∉ v.before.1.2 ∧ (u,c) ∈ v.answer.state.1.2 ∧
      (∃ τ, y.ops v.answer.op = .update u τ) ∧ output y v.answer.op = some secret ∧
      ResponseAt D f ω v u c secret z := by
  have resp := ok.answer
  unfold Answered at resp
  split at resp
  · rename_i u c req
    obtain ⟨op,reply,used⟩ := resp
    obtain ⟨raw,hit,ret⟩ := Option.map_eq_some_iff.mp (Sum.inr.inj (reply.symm.trans got))
    obtain ⟨fresh,i,τ,secret,idx,old,up,out,enc⟩ := read_event ok.start.retained hit
    have id : v.answer.op = i := op.trans (by rw [idx]; rfl)
    refine ⟨u,c,secret,id ▸ idx,id ▸ old,fresh,?_,⟨τ,id ▸ up⟩,id ▸ out,.inr ⟨req,?_⟩⟩
    · simp [used,hit]
    rw [enc,op]
    exact ret.symm
  · rename_i u c req
    obtain ⟨op,reply,used⟩ := resp
    obtain ⟨raw,hit,ret⟩ := Option.map_eq_some_iff.mp (Sum.inr.inj (reply.symm.trans got))
    obtain ⟨fresh,i,τ,secret,idx,old,up,out,enc⟩ := read_event ok.start.retained hit
    have id : v.answer.op = i := op.trans (by rw [idx]; rfl)
    refine ⟨u,c,secret,id ▸ idx,id ▸ old,fresh,?_,⟨τ,id ▸ up⟩,id ▸ out,.inl ⟨req,?_⟩⟩
    · simp [used,hit]
    rw [enc,op]
    exact ret.symm
  · obtain ⟨msg,eq,_⟩ := resp
    rw [eq] at got
    contradiction

def ReadFrom (D : Data U Ω P n) (f : Transform Ω n) (ω : Coins Ω (Bits n))
    (p v : Frame U Ω P n) (z : Bits n) : Prop :=
  ∃ c e sender secret, p.answer.reply = .inl (.published c e) ∧
    p.answer.state.1.1.group = some sender ∧ e.id = v.answer.op ∧
    sender.index e.author c = some e.id ∧ v.before.1.1.index e.author c = some e.id ∧
    (e.author,c) ∉ v.before.1.2 ∧ (e.author,c) ∈ v.answer.state.1.2 ∧
    (∃ τ, sender.whole.ops e.id = .update e.author τ) ∧
    (sender.tree e.author).secret sender.whole.keys = some secret ∧
    ResponseAt D f ω v e.author c secret z

theorem origin (ok : Sound D f (D.derived f).game k ω w A)
    (part : journal (D.derived f).game k ω w A = pre ++ v :: tail)
    (got : v.answer.reply = .inr (some z)) :
    ∃ p ∈ pre, ReadFrom D f ω p v z := by
  have mem : v ∈ journal (D.derived f).game k ω w A :=
    part.symm ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨u,c,secret,idx,old,fresh,used,⟨τ,up⟩,out,ret⟩ := read_frame (ok.visit mem) got
  obtain ⟨p,issued,d,e,reply,id⟩ := earlier part old
  have first : p ∈ journal (D.derived f).game k ω w A := part.symm ▸ List.mem_append_left _ issued
  obtain ⟨_,_,sender,group,pin,_,root⟩ := ok.posted first reply
  have start : p.answer.state.1.1.index e.author d = some e.id := by rw [State.index,group]; exact pin
  have second := (ok.progress part issued).stable _ _ _ start
  rw [← id] at idx up out
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (v.before.1.1.unique second idx)
  refine ⟨p,issued,d,e,sender,secret,reply,group,id,pin,second,fresh,used,⟨τ,?_⟩,root.trans out,ret⟩
  have published := (ok.visit first).stop.retained
  have posted := (D.resolves _ start).1
  have prior := (published.op _ posted).symm.trans up
  simpa [Data.sample,group] using prior

theorem raw_origin (ok : Sound D Data.unchanged D.controller.source.game k ω w A)
    (part : journal D.controller.source.game k ω w A = pre ++ v :: tail)
    (got : v.answer.reply = .inr (some z)) :
    ∃ p ∈ pre, ReadFrom D Data.unchanged ω p v z := by
  rw [← D.original] at ok part
  exact origin ok part got

end Proofs.BeeKEM.Security.Live.Agreement
