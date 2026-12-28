module

public import Proofs.BeeKEMVariants.D1.Paths.AccessInstall

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Traverse
variable {α β γ A : Type} {Q M n i j k : ℕ} {x : Fin M} {q : Fin Q}
  {e : ℕ → Fin Q} {ids : View} {s : Site Q M α γ}
  {a : Variants.C1.Event (Fin M)} {c : Change} {tr : Stage.Trace Q M α β γ A}

structure Origin (tr : Trace Q M α β γ A) (n i : ℕ) (q : Fin Q) : Prop where
  le : n ≤ Q
  mem : i ∈ (tr.base n).state.hist.seen
  earlier : q.val < n
  pub : tr.Posted q ((tr.base n).state.hist.event i)
  rank : (tr.idx q).state.hist.rank = i
  born : lookup tr.flags i = some q
  raw : Recover.messages tr n i = tr.patch q

theorem origin (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen) :
    ∃ q, Origin tr n i q := by
  obtain ⟨b,_,_,_⟩ := (tr.sound n le).old mem
  obtain ⟨q,lt,pub,rank,_,raw,_⟩ := Recover.from_history tr b n le i mem
  have born := tr.birth pub
  rw [rank] at born
  exact ⟨q,le,mem,lt,pub,rank,born,raw⟩

theorem Origin.ext (ok : Origin tr n i q) :
    ((tr.idx q).state.hist.publish ((tr.base n).state.hist.event i)).Extends
      (tr.base n).state.hist := by
  have h := (tr.later (n := q.val+1) ok.earlier ok.le).hist
  rw [tr.ending,Trace.after,(Stage.Index.send q ok.pub).1] at h
  exact h

theorem Origin.past (ok : Origin tr n i q) :
    (tr.base n).state.hist.dag.past i =
      (tr.idx q).state.hist.inbox ((tr.base n).state.hist.event i).author := by
  let g := (tr.idx q).state.hist
  let a := (tr.base n).state.hist.event i
  have hit : i ∈ (g.publish a).seen :=
    (Finset.mem_insert.mpr (.inl ok.rank.symm))
  have eq := ok.ext.past _ hit
  rw [eq]
  exact (congrArg (g.publish a).dag.past ok.rank.symm).trans (g.publish_past a)

theorem Origin.root (ok : Origin tr n i q) (x : Fin M) :
    (D1Reset.OnTrace.history tr x n i).header = Address.birthHeader tr x q :=
  Address.retained tr x n ok.le ok.mem ok.born

theorem Origin.earlier_header (ok : Origin tr n i q) (x : Fin M)
    (seen : j ∈ (tr.idx q).state.hist.seen) :
    (D1Reset.OnTrace.history tr x n j).header =
      (D1Reset.OnTrace.history tr x q.val j).header := by
  rw [tr.old] at seen
  obtain ⟨b,_,born,_⟩ := (tr.sound q.val q.isLt.le).old seen
  have now := (tr.later ok.earlier.le ok.le).hist.seen seen
  rw [Address.retained tr x n ok.le now born,Address.retained tr x q.val q.isLt.le seen born]

def instruction (tr : Trace Q M α β γ A) (e : ℕ → Fin Q) (q : Fin Q)
    (a : Variants.C1.Event (Fin M)) : Operation Q :=
  let p := Address.args tr q a
  match p.source with
  | none => .first (Address.list e p.births)
  | some j => .revise (e j) (action (tr.idx q).state.hist ((tr.idx q).book j) a)

def item (tr : Trace Q M α β γ A) (e : ℕ → Fin Q) (n i : ℕ) : Packet Q M α γ :=
  let a := (tr.base n).state.hist.event i
  let q := (lookup tr.flags i).getD (e i)
  ⟨e i,a,Recover.messages tr n i,instruction tr e q a⟩

theorem Origin.item (ok : Origin tr n i q) (e : ℕ → Fin Q) :
    D1Access.item tr e n i = ⟨e i,(tr.base n).state.hist.event i,Recover.messages tr n i,
      instruction tr e q ((tr.base n).state.hist.event i)⟩ := by
  rw [D1Access.item,ok.born]
  rfl

end BeeKEMVariants.Dynamic.D1Access
