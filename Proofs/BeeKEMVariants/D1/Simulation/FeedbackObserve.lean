module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackReplay

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

open Stage D1Wire ScalarTransfer.KeyLaw UniformEntry
noncomputable section

variable {q : Fin Q} {a : Variants.C1.Event (Fin M)} {req : Request (Fin M)}
  {i : ℕ} {y : Fin M}

def main (s : Log Q M) (q : Fin Q) (u : Command M) (a : Variants.C1.Event (Fin M))
    (counter : ℕ) (bytes group auth : Word) : Meta.Frame (Fin M) :=
  let st := s.idx.state
  let h := st.hist
  let seen := h.inbox a.author
  let refs := Head.LocalName.links (Head.LocalName.address st) (s.site a.author).top.wire
  let edit := match sourceVersion s.idx.book h a.author with
    | some v => Sum.inl (action h v a)
    | none => Sum.inr ((listAt (h.publish a) (Roster.post h a)).map
        (Head.LocalName.address (s.idx.next q u).state))
  ⟨group,⟨⟨(a.author,counter),refs⟩,.inr ⟨Meta.operation h a,seen.card,
    Threshold.size h.event seen,(s.idx.work q u).n,edit,bytes.length⟩⟩,bytes,auth⟩

def newPaper (old new : Head.Archive (Fin M) Unit) : Option (Head.Note (Fin M) Unit) :=
  if old.length < new.length then new.head? else none

def observe (s : Log Q M) (q : Fin Q) (r : Request (Fin M))
    (p : ℕ) (reply group auth : Word) : Option (Meta.Frame (Fin M)) :=
  match s.idx.plan (.inr r) with
  | .publish a => some (main s q (.inr r) a (pubCount reply) (payload p reply) group auth)
  | .receive x _ =>
    (newPaper (s.site x).files ((advance s q r).site x).files).map
      fun note ↦ Meta.attach s.idx.state note group auth
  | _ => none

variable {α β γ : Type} (tr : Trace Q M α β γ A)
    (w : ℕ) (group auth : Word)

theorem public_idx (q : Fin Q) : (publicLog tr q.val).idx = tr.idx q := (tr.old q).symm

theorem public_station (q : Fin Q) (x : Fin M) :
    (publicLog tr q.val).site x = Meta.station tr q x := rfl

theorem main_eq (pub : tr.Posted q a) (bytes : Word) :
    main (publicLog tr q.val) q (tr.cmd q) a ((tr.idx q).state.count a.author+1)
      bytes group auth =
      ⟨group,Meta.record tr q a bytes.length,bytes,auth⟩ := by
  have head : Meta.causal tr q a =
      ⟨(a.author,(tr.idx q).state.count a.author+1),
        Head.LocalName.links (Head.LocalName.address (tr.idx q).state)
          (Meta.station tr q a.author).top.wire⟩ := by
    rw [← Meta.prior_links,← Meta.author_count tr pub]
  simp only [main,public_idx,public_station,Meta.record,head,Meta.mainData,Meta.actionData,
    Meta.source,Meta.historyList,Meta.afterState,tr.ending,Trace.after,Trace.frame]
  cases sourceVersion (tr.idx q).book (tr.idx q).state.hist a.author <;> rfl

theorem received (cmd : tr.cmd q = .inr req)
    (got : (tr.idx q).plan (tr.cmd q) = .receive y i) (reply : Word) :
    let old := (Meta.station tr q y).files
    let new := (Meta.afterStation tr q y).files
    let out := observe (publicLog tr q.val) q req w reply group auth
    (new = old ∧ out = none) ∨
    ∃ rs, 3 ≤ rs.length ∧ rs.length ≤ Meta.missing tr q y i + 4 ∧
      new = Meta.issued tr q y rs :: old ∧
      out = some (Meta.attach (tr.idx q).state (Meta.issued tr q y rs) group auth) := by
  dsimp only
  rw [observe,public_idx,← cmd,got]
  dsimp only
  rw [public_next tr cmd,public_station]
  have eq : (publicLog tr (q.val+1)).site y = Meta.afterStation tr q y := rfl
  rw [eq]
  rcases Meta.received tr got with same | ⟨rs,len,bound,born⟩
  · exact .inl ⟨same,by simp only [newPaper,same,lt_self_iff_false,↓reduceIte,Option.map_none]⟩
  · refine .inr ⟨rs,len,bound,born,?_⟩
    simp only [newPaper,born,List.length_cons,Nat.lt_succ_self,↓reduceIte,
      List.head?_cons,Option.map_some]

theorem quiet (cmd : tr.cmd q = .inr req)
    (unposted : ∀ a, ¬tr.Posted q a)
    (unreceived : ∀ y i, (tr.idx q).plan (tr.cmd q) ≠ .receive y i) (reply : Word) :
    observe (publicLog tr q.val) q req w reply group auth = none := by
  rw [observe,public_idx,← cmd]
  cases d : (tr.idx q).plan (tr.cmd q) with
  | publish a => exact (unposted a (Stage.Index.event_iff.mpr d)).elim
  | receive y i => exact (unreceived y i d).elim
  | _ => rfl

variable (W : Wire P) (run : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

def answer (S : Setup P bits) (W : Wire P) (run : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (q : Fin Q) (held : Held (P z).SK) (read : Option (Bits (bits z))) :=
  D1Port.replyCode S W z (response (run.app q).data (run.cmd q) (run.patch q) held read)

theorem published (cmd : run.cmd q = .inr req) (pub : run.Posted q a)
    (honest : run.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, (padded id w).ok (W.pk z (generate S z v).1))
    (held : Held (P z).SK) (read : Option (Bits (bits z))) :
    observe (publicLog run q.val) q req w (answer S W run q held read) group auth =
      some (Meta.message run W q a (padded id w) group auth) := by
  have plan := Stage.Index.event_iff.mp pub
  rw [observe,public_idx,← cmd,plan]
  unfold answer response
  change (run.app q).data.idx.plan (run.cmd q) = _ at plan
  simp only [plan,pubCount_eq,payload_eq]
  rw [show (run.app q).data.idx = run.idx q from rfl,main_eq run group auth pub]
  have len := Meta.message_size (W:=W) run honest pub ok group auth
  unfold Meta.message at len
  dsimp only at len
  rw [len]
  rfl

theorem submitted (p : Frontier.Inputs S W m t r)
    (cmd : run.cmd q = .inr req) (pub : run.Posted q a)
    (ordinary : run.π = Embedding.primitive S z) (honest : run.lane = Recover.lane S z X)
    (ok : ∀ v : Seed S z, (padded id w).ok (W.pk z (generate S z v).1))
    (held : Held (P z).SK) (read : Option (Bits (bits z))) :
    (observe (publicLog run q.val) q req w (answer S W run q held read) group auth).map
      (Meta.encode run.anchor) =
      some (Meta.submit p run X q a (padded id w) group auth).value := by
  rw [published w group auth W run cmd pub honest ok,Meta.submit_eq p run ordinary honest pub]
  rfl

end

end BeeKEMVariants.Dynamic.Feedback
