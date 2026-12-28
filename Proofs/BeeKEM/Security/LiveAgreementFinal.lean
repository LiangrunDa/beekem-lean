module

public import Proofs.BeeKEM.Security.LiveAgreementCut

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

open IdealSecret SingleChallenge

variable {U Ω : Type} [DecidableEq U] {P : Suite} {n k i : Nat}
    {x : U} {g : Group U P} {y : Sample U P}

variable {D : Data U Ω P n} {f : Transform Ω n} {G : Machine U Ω P n}
    {ω : Coins Ω (Bits n)} {w : Nat → Bool} {A : Game.Player U (Response U P n)}
    {st : Backend U Ω P} {j : Nat} {a : Strategy U (Response U P n)}
    {pre tail : List (Frame U Ω P n)} {p v : Frame U Ω P n}
    {u : U} {τ : Tape P}

theorem Commit.view {s t : State U Ω P} {r : Request U} {c : Nat} {e : Entry U P}
    (ok : Commit D s r t i c e) :
    ∃ prior, s.group = some prior ∧ e.parents = prior.inbox e.author ∧
      (D.sample t).net.materialize ((D.sample t).net.dag.past e.id) = prior.tree e.author := by
  obtain ⟨b,a,legal,_,_,fromGroup,rfl,rfl,rfl,rfl,rfl⟩ := ok
  refine ⟨b,fromGroup,?_,?_⟩
  · rw [b.publish_entry]
  rw [b.publish_entry]
  exact b.tree_new a

def Recovered (g : Group U P) (x : U) (i k : Nat) (p : Frame U Ω P n) : Prop :=
  ∃ c e prior sender, p.answer.reply = .inl (.published c e) ∧ e.id = i ∧
    p.request = .update e.author ∧ p.before.1.1.group = some prior ∧
    p.answer.state.1.1.group = some sender ∧
    e.parents = prior.inbox e.author ∧ (prior.tree e.author).Member x ∧
    sender.index e.author c = some i ∧
    g.whole.net.historical (g.inbox x) i = sender.tree e.author ∧
    g.decrypt x i k = (sender.tree e.author).secret sender.whole.keys ∧
    ((sender.tree e.author).secret sender.whole.keys).isSome = true

theorem prefix_recover (ok : Sound D f (D.derived f).game k ω w A)
    (part : journal (D.derived f).game k ω w A = pre ++ tail)
    (present : (point (D.derived f).game k ω w A tail).group = some g)
    (hi : i ∈ g.inbox x) (keep : Retained g x i k) : ∃! p, p ∈ pre ∧ Recovered g x i k p := by
  have old : i ∈ (D.sample (point (D.derived f).game k ω w A tail)).seen := by
    simpa [Data.sample,present] using g.sub _ hi
  obtain ⟨p,mem,c,e,sent,id⟩ := prefix_source part old
  have issued : p ∈ journal (D.derived f).game k ω w A := part.symm ▸ List.mem_append_left _ mem
  refine ⟨p,⟨mem,?_⟩,?_⟩
  · have localOk := (ok.at_point part).localCorrect _ present x
    obtain ⟨decoded,available⟩ := local_recover localOk (.refl _) hi keep
    obtain ⟨author,t,up,member,_⟩ := keep
    have ext : Extends (D.sample p.answer.state.1.1) g.whole := by
      simpa [Data.sample,present] using ((prefix_state part).later p mem).extendsSample
    unfold journal at issued
    dsimp only at issued
    have fresh := commit issued sent
    obtain ⟨_,_,event,entryEq,sender,post,pin,treeEq,root⟩ := fresh.serial
    obtain ⟨prior,priorEq,parents,start⟩ := fresh.view
    have req := fresh.kind
    have authorEq := congrArg Entry.author entryEq
    change e.author = ((D.sample p.answer.state.1.1).ops e.id).author at authorEq
    rw [id] at event pin treeEq root start req authorEq
    have same := (ext.op i event).symm.trans up
    rw [same,Action.author] at authorEq
    rw [same,actionRequest] at req
    have view := (ext.tree i event).trans start
    rw [view] at member
    have localTree := (in_history (g := g) (.refl _) hi).trans (unchanged ext event).symm
    have eq : (sender.tree e.author).secret sender.whole.keys = output g.whole i :=
      root.trans (ext.output event).symm
    refine ⟨c,e,prior,sender,sent,id,?_,priorEq,post,parents,member,pin,localTree.trans treeEq.symm,
      decoded.trans eq.symm,?_⟩
    · rw [authorEq,req]
    rw [eq]
    exact available
  rintro p' ⟨other,_,_,_,_,sent',id',_⟩
  exact one_publication (part.symm ▸ List.mem_append_left _ other) issued ⟨_,_,sent',id'⟩
    ⟨_,_,sent,id⟩

theorem raw_prefix_recover (ok : Sound D Data.unchanged D.controller.source.game k ω w A)
    (part : journal D.controller.source.game k ω w A = pre ++ tail)
    (present : (point D.controller.source.game k ω w A tail).group = some g)
    (hi : i ∈ g.inbox x) (keep : Retained g x i k) : ∃! p, p ∈ pre ∧ Recovered g x i k p := by
  rw [← D.original] at ok part present
  exact prefix_recover ok part present hi keep

theorem prefix_cuc (ok : Sound D f (D.derived f).game k ω w A)
    (part : journal (D.derived f).game k ω w A = pre ++ tail)
    (present : (point (D.derived f).game k ω w A tail).group = some g)
    (hi : i ∈ g.inbox x) (up : g.whole.ops i = .update u τ)
    (member : (g.whole.net.materialize (g.whole.net.dag.past i)).Member x)
    (all : (localLedger x (g.inbox x) pre).card ≤ k) :
    ∃! p, p ∈ pre ∧ Recovered g x i k p := by
  rw [← prefix_entries part present x] at all
  exact prefix_recover ok part present hi ⟨u,τ,up,member,.inl all⟩

theorem full_cuc (ok : Sound D f (D.derived f).game k ω w A)
    (limit : Game.QueryBound A k)
    (part : journal (D.derived f).game k ω w A = pre ++ tail)
    (present : (point (D.derived f).game k ω w A tail).group = some g)
    (hi : i ∈ g.inbox x) (up : g.whole.ops i = .update u τ)
    (member : (g.whole.net.materialize (g.whole.net.dag.past i)).Member x) :
    ∃! p, p ∈ pre ∧ Recovered g x i k p :=
  prefix_recover ok part present hi ⟨u,τ,up,member,.inl (local_bound limit part present x)⟩

theorem raw_full_cuc (ok : Sound D Data.unchanged D.controller.source.game k ω w A)
    (limit : Game.QueryBound A k)
    (part : journal D.controller.source.game k ω w A = pre ++ tail)
    (present : (point D.controller.source.game k ω w A tail).group = some g)
    (hi : i ∈ g.inbox x) (up : g.whole.ops i = .update u τ)
    (member : (g.whole.net.materialize (g.whole.net.dag.past i)).Member x) :
    ∃! p, p ∈ pre ∧ Recovered g x i k p := by
  rw [← D.original] at ok part present
  exact full_cuc ok limit part present hi up member

theorem prefix_window (ok : Sound D f (D.derived f).game k ω w A)
    (part : journal (D.derived f).game k ω w A = pre ++ tail)
    (present : (point (D.derived f).game k ω w A tail).group = some g)
    (hi : i ∈ g.inbox x) (up : g.whole.ops i = .update u τ)
    (member : (g.whole.net.materialize (g.whole.net.dag.past i)).Member x)
    (bound : g.whole.net.Bound (g.whole.net.dag.atEvent i) x j)
    (recent : ((localLedger x (g.inbox x) pre).filter (j < ·)).card < k) :
    ∃! p, p ∈ pre ∧ Recovered g x i k p := by
  rw [← prefix_entries part present x] at recent
  exact prefix_recover ok part present hi ⟨u,τ,up,member,.inr ⟨j,bound,recent⟩⟩

variable {e : Entry U P} {c : Nat} {prior : Group U P}

theorem at_sender (part : journal (D.derived f).game k ω w A = pre ++ tail)
    (present : (point (D.derived f).game k ω w A tail).group = some g)
    (mem : p ∈ pre) (req : p.request = .update u) (sent : p.answer.reply = .inl (.published c e))
    (start : p.before.1.1.group = some prior) (member : (prior.tree u).Member x) :
    e.id ∈ g.whole.seen ∧ e.parents = g.whole.net.dag.past e.id ∧
    (∃ t, g.whole.ops e.id = .update u t) ∧
    (g.whole.net.materialize (g.whole.net.dag.past e.id)).Member x := by
  have post : p ∈ journal (D.derived f).game k ω w A := part.symm ▸ List.mem_append_left _ mem
  unfold journal at post
  dsimp only at post
  have call := commit post sent
  have ext : Extends (D.sample p.answer.state.1.1) g.whole := by
    simpa [Data.sample,present] using ((prefix_state part).later p mem).extendsSample
  obtain ⟨_,_,hi,entryEq,_⟩ := call.serial
  have parents := (congrArg Entry.parents entryEq).trans (ext.past _ hi).symm
  obtain ⟨b,board,_,treeEq⟩ := call.view
  obtain rfl := Option.some.inj (board.symm.trans start)
  have action := req.symm.trans call.kind
  have author := congrArg Entry.author entryEq
  change e.author = ((D.sample p.answer.state.1.1).ops e.id).author at author
  refine ⟨(ext.retained _ hi).1,parents,?_⟩
  rw [ext.op _ hi,ext.tree _ hi,treeEq,author]
  cases op : (D.sample p.answer.state.1.1).ops e.id with
  | update a t =>
    rw [op,actionRequest] at action
    obtain rfl := Request.update.inj action
    exact ⟨⟨t,rfl⟩,member⟩
  | _ => rw [op,actionRequest] at action; contradiction

theorem sender_cuc (ok : Sound D f (D.derived f).game k ω w A)
    (part : journal (D.derived f).game k ω w A = pre ++ tail)
    (present : (point (D.derived f).game k ω w A tail).group = some g)
    (mem : p ∈ pre) (req : p.request = .update u) (sent : p.answer.reply = .inl (.published c e))
    (start : p.before.1.1.group = some prior) (member : (prior.tree u).Member x)
    (seen : e.id ∈ g.inbox x)
    (enoughKeys : (localLedger x (g.inbox x) pre).card ≤ k ∨
      ∃ b, g.whole.net.Bound (g.whole.net.dag.atEvent e.id) x b ∧
        ((localLedger x (g.inbox x) pre).filter (b < ·)).card < k) :
    Recovered g x e.id k p := by
  obtain ⟨_,_,⟨t,up⟩,was⟩ := at_sender part present mem req sent start member
  rw [← prefix_entries part present x] at enoughKeys
  obtain ⟨p',⟨old,holds⟩,_⟩ := prefix_recover ok part present seen ⟨u,t,up,was,enoughKeys⟩
  have eq : p' = p := by
    obtain ⟨_,_,_,_,reply,id,_⟩ := holds
    exact one_publication (part.symm ▸ List.mem_append_left _ old)
      (part.symm ▸ List.mem_append_left _ mem) ⟨_,_,reply,id⟩ ⟨_,_,sent,rfl⟩
  exact eq ▸ holds

theorem raw_sender_full (ok : Sound D Data.unchanged D.controller.source.game k ω w A)
    (limit : Game.QueryBound A k)
    (part : journal D.controller.source.game k ω w A = pre ++ tail)
    (present : (point D.controller.source.game k ω w A tail).group = some g)
    (mem : p ∈ pre) (req : p.request = .update u) (sent : p.answer.reply = .inl (.published c e))
    (start : p.before.1.1.group = some prior) (member : (prior.tree u).Member x)
    (seen : e.id ∈ g.inbox x) : Recovered g x e.id k p := by
  rw [← D.original] at ok part present
  apply sender_cuc ok part present mem req sent start member seen
  rw [← prefix_entries part present]
  exact .inl (local_bound limit part present x)

theorem raw_sender_kappa (ok : Sound D Data.unchanged D.controller.source.game k ω w A)
    (part : journal D.controller.source.game k ω w A = pre ++ tail)
    (present : (point D.controller.source.game k ω w A tail).group = some g)
    (mem : p ∈ pre) (req : p.request = .update u) (sent : p.answer.reply = .inl (.published c e))
    (start : p.before.1.1.group = some prior) (member : (prior.tree u).Member x)
    (seen : e.id ∈ g.inbox x) (common : j ∈ e.parents)
    (rot : (g.whole.net.msg j).Rotates x)
    (same : ∀ l ∈ g.inbox x, j < l → ¬ (g.whole.net.msg l).Adds x)
    (recent : (g.whole.net.rotationsAfter (g.inbox x) x j).card < k) :
    Recovered g x e.id k p := by
  rw [← D.original] at ok part present
  apply sender_cuc ok part present mem req sent start member seen
  obtain ⟨_,parents,_,_⟩ := at_sender part present mem req sent start member
  rw [parents] at common
  rw [← prefix_entries part present]
  refine .inr ⟨j+1,.inr ⟨j,Finset.mem_insert_of_mem common,rfl,rot⟩,?_⟩
  rw [Network.issued_after _ _ _ _ same,Finset.card_image_of_injective _ Nat.succ_injective]
  exact recent

end Proofs.BeeKEM.Security.Live.Agreement
