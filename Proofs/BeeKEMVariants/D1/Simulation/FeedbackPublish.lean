module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackSend

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

namespace Send
noncomputable section
open Stage D1Wire ScalarTransfer.KeyLaw UniformEntry
variable {α β γ : Type} {q : Fin Q} {a : Variants.C1.Event (Fin (M+1))}
    (tr : Trace Q (M+1) α β γ A)

def page (n : ℕ) (prev : Word) := Core.code tr (Sites.cache tr) n prev
def postPage (q : Fin Q) := page tr (q.val+1) (Core.result tr q)

theorem counter (n : ℕ) (d : Word) : Core.counter (page tr n d) = n := by
  simp only [page,Core.code,Core.counter,Core.save,Inspect.qTag,left_pair,unaryWord_length]

theorem here_eq (n : ℕ) (d : Word) (x : Fin (M+1)) :
    here (page tr n d) x.val = Local.code (Sites.current tr n x) := by
  simp only [here,page,Core.code,Core.save,Core.site,right_pair,Sites.cache,get_arr]

theorem led (n : ℕ) (d : Word) :
    left (Core.ledger (page tr n d)) = Core.recorded Q (tr.base n).state := by
  simp only [page,Core.code,Core.ledger,Core.save,Core.recorded,left_pair,right_pair,
    D1Logic.core_encode]

theorem book (q : Fin Q) (d : Word) : Core.db (page tr q.val d) = Serial.books tr q := by
  simp only [page,Core.code,Core.db,Core.save,Serial.books,tr.old,left_pair,right_pair]

theorem dec (q : Fin Q) :
    Core.decision (postPage tr q) = D1Port.decisionCode ((tr.idx q).plan (tr.cmd q)) := by
  simp only [postPage,page,Core.code,Core.decision,Core.save,Core.result,left_pair,right_pair]

theorem main_eq (pub : tr.Posted q a) (d : Word) (bytes : ℕ) :
    main (M+1) Q (page tr q.val d) (postPage tr q) ((tr.idx q).state.count a.author+1) bytes =
      (Meta.fields tr.anchor).put (Meta.record tr q a bytes) := by
  have who : D1Logic.uid (right (Core.decision (postPage tr q))) = a.author.val := by
    rw [dec,Stage.Index.event_iff.mp pub,← D1Logic.decision_eq,D1Logic.decision,
      D1Logic.post,right_pair,D1Logic.uid_ev]
  have refs : Local.links (M+1) (here (page tr q.val d) a.author.val) =
      ((Meta.causal tr q a).refs.map Local.ref) := by
    rw [here_eq,Sites.pre,Local.links_eq,Meta.prior_links]
  have headEq := Serial.heads_eq tr.anchor (Meta.causal tr q a)
  rw [Meta.author_count tr pub] at headEq
  have prior : left (Core.ledger (page tr q.val d)) = Serial.before tr q := by
    rw [led,Serial.before,tr.old]
  have new : left (Core.ledger (postPage tr q)) = Serial.after tr q :=
    led tr _ _
  unfold main
  dsimp only
  rw [who,refs,counter,book,prior,new,dec,Serial.body_eq tr pub]
  change Serial.heads a.author.val ((tr.idx q).state.count a.author+1) _ ++ _ = _
  dsimp only at headEq
  rw [headEq]
  rfl

variable (g : Labels) (p : ℕ) (seed : Word) (W : Wire P)
    (run : Trace Q (M+1) (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1+1))}

def mainTag (q : Fin Q) (a : Variants.C1.Event (Fin (M+1))) :=
  let msg := Meta.message run W q a (padded id p) (g.group z) []
  Frame.tag g z seed q.val run.anchor msg.info msg.data

theorem publish (pub : run.Posted q a) (honest : run.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, (padded id p).ok (W.pk z (generate S z v).1))
    (prev : Word) (held : Held (P z).SK) (read : Option (Bits (bits z))) :
    tell g (M+1) Q z p seed (page run q.val prev) (postPage run q)
      (answer S W run q held read) =
    Meta.encode run.anchor
      (Meta.message run W q a (padded id p) (g.group z) (mainTag g p seed W run q a)) := by
  have plan := Stage.Index.event_iff.mp pub
  have kind : D1Logic.kind (Core.decision (postPage run q)) = 2 := by
    rw [dec,plan,← D1Logic.decision_eq,D1Logic.decision,D1Logic.kind_post]
  have length := Meta.message_size (W := W) run honest pub ok (g.group z) []
  unfold Meta.message at length
  dsimp only at length
  change (run.app q).data.idx.plan (run.cmd q) = _ at plan
  have idx : (run.app q).data.idx.state.count a.author = (run.idx q).state.count a.author := rfl
  simp only [tell,kind,↓reduceIte,counter,answer,response,plan,pubCount_eq,payload_eq,
    idx,length,main_eq run pub]
  rw [Frame.write_eq]
  rfl

theorem submit (I : Inputs S W m t r)
    (pub : run.Posted q a) (ordinary : run.π = Embedding.primitive S z)
    (honest : run.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, (padded id p).ok (W.pk z (generate S z v).1))
    (prev : Word) (held : Held (P z).SK) (read : Option (Bits (bits z))) :
    tell g (M+1) Q z p seed (page run q.val prev) (postPage run q)
      (answer S W run q held read) =
    (Meta.submit I run X q a (padded id p) (g.group z) (mainTag g p seed W run q a)).value := by
  rw [publish g p seed W run pub honest ok,Meta.submit_eq I run ordinary honest pub]

end
end Send

end BeeKEMVariants.Dynamic.Feedback
