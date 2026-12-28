module

public import Proofs.BeeKEMVariants.D1.Paths.ResetTrace

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Reset.OnTrace
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage Roster

variable {P S W A : Type} {M Q n : ℕ} {q : Fin Q} {t : Tables M}
  {a : Variants.C1.Event (Fin M)} (z : Trace Q M P S W A)

def list (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  listAt ((z.idx q).state.hist.publish a) (post (z.idx q).state.hist a)

def publicRows (q : Fin Q) (a : Variants.C1.Event (Fin M)) : Reader M (Option P) :=
  fun j ↦ ((((z.idx q).state.hist.publish a).event j).author,cached z q j)

def result (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  make q (publicRows z q a) (list z q a)

theorem before (x : Fin M) (q : Fin Q) :
    Archive x (z.idx q).state.hist (z.idx q).book (history z x q.val) := by
  rw [z.old]
  exact invariant z x q.val q.isLt.le

theorem actual (x : Fin M) (pub : z.Posted q a) :
    Coherent x q ((z.idx q).state.hist.publish a) (post (z.idx q).state.hist a)
      (z.frame q) (history z x (q.val+1) (z.idx q).state.hist.rank) := by
  rw [history,dite_eq_left q.isLt]
  exact (before z x q).actual q (u := z.cmd q) (a := a) pub
    (args := fun e ↦ reference (z.idx q).state.hist e (cached z q))
    (key := cached z q) (reference_good ..)

theorem actual_reset (x : Fin M) (pub : z.Posted q a)
    (off : (z.idx q).state.hist.inbox a.author = ∅ ∨
      (z.idx q).state.hist.dag.Fork ((z.idx q).state.hist.inbox a.author)) :
    history z x (q.val+1) (z.idx q).state.hist.rank = (result z q a).frame x := by
  let g := (z.idx q).state.hist
  have ne : g.inbox a.author ≠ g.dag.atEvent (g.dag.cut (g.inbox a.author)) := by
    intro eq
    have nil := (no_source (z.idx q).book g a.author).mpr off
    dsimp only [sourceVersion] at nil
    rw [ite_eq_left eq] at nil
    contradiction
  unfold Trace.Posted at pub
  rw [history,dite_eq_left q.isLt]
  rw [pub,D1Reset.next,Function.update_self]
  dsimp only [reference]
  rw [ite_eq_right ne]
  rfl

theorem actual_time (x : Fin M) (pub : z.Posted q a)
    (off : (z.idx q).state.hist.inbox a.author = ∅ ∨
      (z.idx q).state.hist.dag.Fork ((z.idx q).state.hist.inbox a.author))
    (valid : t.Valid n) :
    let u := result z q a
    let f := u.frame x
    let w := z.frame q
    let k := w.n
    history z x (q.val+1) (z.idx q).state.hist.rank = f ∧
    Coherent x q ((z.idx q).state.hist.publish a) (post (z.idx q).state.hist a) w f ∧
    (∀ r ∈ u.rows, ∃ b : Fin Q, b ≤ q ∧ lookup z.flags r.born = some b ∧
      r.key = some (z.lane (member M b)).1.pair.1) ∧
    u.reads = k ∧ u.rows.length = k ∧ f.commands.length = k-1 ∧
    (install t u).matchesFrame f ∧
    u.physicalSteps x t ≤ 6+24*k ∧ u.writes + u.tableWrites t ≤ 4+10*k ∧
    u.physicalRecords x t ≤ 8+20*k := by
  have eq := actual_reset z x pub off
  have coh := actual z x pub
  rw [eq] at coh
  have good : Available ((z.idx q).state.hist.publish a) (post (z.idx q).state.hist a)
      (cached z q) (publicRows z q a) := fun _ _ ↦ rfl
  have ok : Rebuilt q (publicRows z q a) (list z q a) (z.frame q) (result z q a) := by
    have no := (no_source (z.idx q).book (z.idx q).state.hist a.author).mpr off
    unfold Trace.Posted at pub
    rw [Trace.frame,Stage.Index.work,pub]
    exact publish_spec q (publicRows z q a) no rfl
  have nd : (list z q a).Nodup := (listAt_spec _).1
  obtain ⟨installed,_,_,_,_,budget⟩ := ok.physical coh.fit good nd valid x
  refine ⟨eq,coh,?_,ok.reads,ok.count,ok.commands x,installed,budget⟩
  intro row mem
  obtain ⟨inside,atv,_⟩ := (ok.exactRow _).mp mem
  obtain ⟨b,le,hit,pk⟩ := roster_key z pub (coh.fit.mem_of_leaf inside atv)
  exact ⟨b,le,hit,((ok.public_row coh.fit good mem).2.trans pk)⟩

end BeeKEMVariants.Dynamic.D1Reset.OnTrace
