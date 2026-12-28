module

public import Proofs.BeeKEM.Security.LiveAgreementEarlier

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
    {st : Backend U Ω P} {j : Nat} {a : Strategy U (Response U P n)}

variable {v p : Frame U Ω P n} {pre tail : List (Frame U Ω P n)}

def Retained (g : Group U P) (x : U) (i k : Nat) : Prop :=
  ∃ u τ, g.whole.ops i = .update u τ ∧
    (g.whole.net.materialize (g.whole.net.dag.past i)).Member x ∧
    ((g.whole.net.issued (g.inbox x) x).card ≤ k ∨
      ∃ b, g.whole.net.Bound (g.whole.net.dag.atEvent i) x b ∧
        ((g.whole.net.issued (g.inbox x) x).filter (b < ·)).card < k)

theorem Retained.of_kappa {u : U} {τ : Tape P} (up : g.whole.ops i = .update u τ)
    (member : (g.whole.net.materialize (g.whole.net.dag.past i)).Member x)
    (seen : j ∈ g.whole.net.dag.past i) (rot : (g.whole.net.msg j).Rotates x)
    (same : ∀ l ∈ g.inbox x, j < l → ¬ (g.whole.net.msg l).Adds x)
    (recent : (g.whole.net.rotationsAfter (g.inbox x) x j).card < k) :
    Retained g x i k := by
  refine ⟨_,_,up,member,.inr ⟨j+1,.inr ⟨j,Finset.mem_insert_of_mem seen,rfl,rot⟩,?_⟩⟩
  rw [Network.issued_after _ _ _ _ same,Finset.card_image_of_injective _ Nat.succ_injective]
  exact recent

theorem local_recover (ok : (g.localSample x).Correct) (ext : Extends g.whole y)
    (hi : i ∈ g.inbox x) (retain : Retained g x i k) :
    g.decrypt x i k = output y i ∧ (output y i).isSome = true := by
  obtain ⟨u,τ,up,member,enough⟩ := retain
  have solved := ok.updates i hi u τ up x member
  rw [output,ext.output (g.sub x hi),up,Action.output]
  refine ⟨?_,rfl⟩
  rcases enough with fits | ⟨b,bound,recent⟩
  · have eq : (Retention.last k).keep (g.whole.net.issued (g.inbox x) x) =
        Retention.all.keep (g.whole.net.issued (g.inbox x) x) :=
      List.take_of_length_le (by simpa using fits)
    simp only [Group.decrypt,Network.wallet,Network.archive,eq]
    exact solved.2.1
  exact solved.2.2 k b bound recent

def Corresponds (k i : Nat) (p v : Frame U Ω P n) : Prop :=
  ∃ c e x, p.answer.reply = .inl (.published c e) ∧ e.id = i ∧
    v.request = .deliver e.author c x ∧ v.answer.reply = .inl (.delivered i) ∧
    ∃ sender prior receiver,
      p.answer.state.1.1.group = some sender ∧
      v.before.1.1.group = some prior ∧ v.answer.state.1.1.group = some receiver ∧
      sender.index e.author c = some i ∧ prior.index e.author c = some i ∧
      prior.ready x i = true ∧ receiver.ready x i = false ∧
      e.parents = prior.whole.net.dag.past i ∧ e.msg = prior.whole.net.msg i ∧
      receiver.whole.net.historical (receiver.inbox x) i = sender.tree e.author ∧
      (prior.inbox x ⊆ e.parents → receiver.tree x = sender.tree e.author) ∧
      (prior.inbox x = e.parents → ∀ pk, (prior.tree x).key x = some pk → x ≠ e.author →
        processMessage (prior.tree x) e.msg x (prior.whole.keys.sk pk) =
          (sender.tree e.author,(sender.tree e.author).secret sender.whole.keys)) ∧
      (receiver.decrypt x i k = ((sender.tree e.author).key x).bind fun pk ↦
        if pk ∈ receiver.whole.net.archive (receiver.inbox x) x (.last k)
        then (sender.tree e.author).secret sender.whole.keys else none) ∧
      (Retained receiver x i k →
        receiver.decrypt x i k = (sender.tree e.author).secret sender.whole.keys ∧
          ((sender.tree e.author).secret sender.whole.keys).isSome = true)

theorem pair (ok : Sound D f G k ω w A)
    (part : journal G k ω w A = pre ++ v :: tail) (mem : p ∈ pre)
    (sent : Emitted i p.answer.reply) (got : v.answer.reply = .inl (.delivered i)) :
    Corresponds k i p v := by
  let z := D.sample (G.finalState A k w ω).1.1
  have first : p ∈ journal G k ω w A := part.symm ▸ List.mem_append_left _ mem
  have second : v ∈ journal G k ω w A := part.symm ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨d,e,answer,id⟩ := sent
  obtain ⟨_,eq,sender,sp,pin,treeEq,outEq⟩ := ok.posted first answer
  rw [id] at eq pin treeEq outEq
  obtain ⟨u,c,x,req,g,hi,pg,idx,ready,received,_,_,_,noMore,hist,decrypt,same,processEq⟩ :=
    ok.transferred second got
  let receiver := g.receive x i hi
  have start : p.answer.state.1.1.index e.author d = some i := by rw [State.index,sp]; exact pin
  have finish : v.before.1.1.index u c = some i := by rw [State.index,pg]; exact idx
  have address := v.before.1.1.unique ((ok.progress part mem).stable _ _ _ start) finish
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj address
  have step := ok.visit second
  have before : Extends g.whole z := by simpa [z,Data.sample,pg] using step.start.retained
  have after : Extends receiver.whole z := by simpa [z,receiver,Data.sample,received] using step.stop.retained
  have msg : e.msg = g.whole.net.msg i :=
    (congrArg Entry.msg eq).trans (before.retained i hi).2
  have past : e.parents = g.whole.net.dag.past i :=
    (congrArg Entry.parents eq).trans (before.past i hi)
  refine ⟨d,e,x,answer,id,req,got,sender,g,receiver,sp,pg,received,pin,idx,ready,
    noMore,past,msg,hist.trans treeEq.symm,?_,?_,?_,?_⟩
  · intro sub
    exact (same (past ▸ sub)).trans treeEq.symm
  · intro eqa pk key other
    rw [msg,outEq,treeEq]
    exact processEq (eqa.trans past) _ key fun h ↦ other (h.trans (congrArg Entry.author eq).symm)
  · rw [outEq,treeEq]
    exact decrypt
  intro h
  rw [outEq]
  exact local_recover (step.stop.localCorrect receiver received x) after (g.received_mem x i hi) h

theorem receipt (ok : Sound D f (D.derived f).game k ω w A)
    (part : journal (D.derived f).game k ω w A = pre ++ v :: tail)
    (got : v.answer.reply = .inl (.delivered i)) :
    ∃ p ∈ pre, Corresponds k i p v := by
  have mem : v ∈ journal (D.derived f).game k ω w A :=
    part.symm ▸ List.mem_append_right _ List.mem_cons_self
  obtain ⟨_,_,_,_,g,hi,present,_⟩ := ok.transferred mem got
  have seen : i ∈ (D.sample v.before.1.1).seen := by simpa [Data.sample,present] using hi
  obtain ⟨p,old,sent⟩ := earlier part seen
  exact ⟨p,old,pair ok part old sent got⟩

theorem raw_receipt (ok : Sound D Data.unchanged D.controller.source.game k ω w A)
    (part : journal D.controller.source.game k ω w A = pre ++ v :: tail)
    (got : v.answer.reply = .inl (.delivered i)) :
    ∃ p ∈ pre, Corresponds k i p v := by
  rw [← D.original] at ok part
  exact receipt ok part got

end Proofs.BeeKEM.Security.Live.Agreement
