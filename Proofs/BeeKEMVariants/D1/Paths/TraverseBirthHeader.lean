module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseReceipt

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Traverse.Address
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Stage D1Path D1Reset.OnTrace

variable {P S W A K : Type} {M Q i j : ℕ} {q : Fin Q} {c : Change} {e : ℕ → Fin Q}
  {a : Variants.C1.Event (Fin M)} {prior : D1Reset.Header Q M}
  (tr : Trace Q M P S W A)

def args (q : Fin Q) (a : Variants.C1.Event (Fin M)) :=
  D1Reset.reference (tr.idx q).state.hist a (cached tr q)

def birthHeader (x : Fin M) (q : Fin Q) :=
  (history tr x (q.val+1) (tr.idx q).state.hist.rank).header

theorem created (x : Fin M) (pub : tr.Posted q a) :
    birthHeader tr x q =
      (D1Reset.advance q (tr.idx q).state.hist.rank x a (history tr x q.val)
        (args tr q a)).header := by
  unfold Trace.Posted at pub
  rw [birthHeader,history,dite_eq_left q.isLt]
  rw [pub,D1Reset.next,Function.update_self]
  rfl

theorem actual_hot (x : Fin M) (pub : tr.Posted q a)
    (old : (args tr q a).source = some j)
    (known : c = action (tr.idx q).state.hist ((tr.idx q).book j) a)
    (same : Same tr.flags e (history tr x q.val j).header prior)
    (size : prior.size = (history tr x q.val j).header.size) :
    let updated := advance (e (tr.idx q).state.hist.rank) a x prior c
    Same tr.flags e (birthHeader tr x q) updated.header ∧
      updated.header.size = (birthHeader tr x q).size ∧
      updated.steps ≤ 5+4*Nat.clog 2 (prior.size+1) ∧
      nextSize prior.size c = (tr.frame q).n := by
  have given : (args tr q a).good (tr.idx q).state.hist a (cached tr q) :=
    D1Reset.reference_good ..
  rw [D1Reset.Input.good,old] at given
  obtain ⟨mem,eq⟩ := given
  have source : sourceVersion (tr.idx q).book (tr.idx q).state.hist a.author =
      some ((tr.idx q).book j) := by
    simp [sourceVersion,eq,(tr.idx q).state.hist.dag.cut_event]
  obtain ⟨b,h⟩ := before tr x q j mem
  rw [← eq] at h
  obtain ⟨_,_,_,permit⟩ := Stage.Index.origin pub
  have legal : Legal ((tr.idx q).book j).n c := known.symm ▸ (edit_ok q permit h.fit).2
  have sameSize : prior.size = ((tr.idx q).book j).n := size.trans h.size
  have both := advance_ok (tr.birth pub) h.fit.wired legal h.output.root h.size same size a x
  have real : birthHeader tr x q =
      reference q (tr.idx q).state.hist.rank a x (history tr x q.val j).header c := by
    rw [created tr x pub,D1Reset.advance,old]
    dsimp only [D1Reset.patch,D1Reset.Frame.header,D1Path.hot,reference]
    rw [choose_eq h.fit h.index h.table,known,withSlots_fst]
  rw [real]
  refine ⟨both.1,both.2.1,?_,?_⟩
  · rw [sameSize]
    exact both.2.2
  unfold Trace.Posted at pub
  rw [sameSize,Trace.frame,Stage.Index.work,pub]
  exact publish_size q source known

theorem actual_rebuild (x : Fin M) (pub : tr.Posted q a)
    (none : (args tr q a).source = Option.none)
    (zero : (e 0).val = 0) (rd : D1Reset.Reader M K)
    (owners : ∀ j ∈ (args tr q a).births, (rd (e j).val).1 = ((args tr q a).read j).1) :
    let id := e (tr.idx q).state.hist.rank
    let ids := list e (args tr q a).births
    let head := resetHeader id x rd ids
    Same tr.flags e (birthHeader tr x q) head ∧
      head.size = (birthHeader tr x q).size ∧
      (D1Reset.make id rd ids).steps x ≤ 2+12*(tr.frame q).n := by
  have given : (args tr q a).good (tr.idx q).state.hist a (cached tr q) :=
    D1Reset.reference_good ..
  rw [D1Reset.Input.good,none] at given
  obtain ⟨off,births,_⟩ := given
  have equal := reset_ok (tr.birth pub) zero owners x
  rw [created tr x pub,D1Reset.advance,none]
  refine ⟨equal.1,equal.2.1,?_⟩
  have bound := equal.2.2
  have size : (args tr q a).births.length = (tr.frame q).n := by
    unfold Trace.Posted at pub
    rw [births,Trace.frame,Stage.Index.work,pub]
    dsimp only
    rw [Stage.publish,(D1Reset.no_source _ _ _).mpr off]
    rfl
  rw [size] at bound
  exact bound

end BeeKEMVariants.Dynamic.D1Traverse.Address
