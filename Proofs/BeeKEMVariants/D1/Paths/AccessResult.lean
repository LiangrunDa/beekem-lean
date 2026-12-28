module

public import Proofs.BeeKEMVariants.D1.Paths.AccessRead

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {s : Site Q M (P z).PK (Bits (bits z))}
open D1Traverse

structure Outcome (e : ℕ → Fin Q) (n i : ℕ) (x : Fin M) (k : ℕ) (out : Option Run) :
    Prop where
  actual : out.map Run.value = Recover.actual p z k tr.lane (tr.step n).value.app.data i x
  reference : out.map Run.value = (refRead tr p k n i x).1
  clamped : out.map Run.value = (refRead tr p (min k Q) n i x).1
  available : out.isSome ↔ Recover.qualifies k (tr.base n).state.hist i x
  success : ∀ y, out = some y → ∃ j b q v,
    Birth.lookup tr.flags i = some q ∧ Birth.lookup tr.flags j = some b ∧
    (D1Correct.historical (tr.base n).state.hist i).key x = some j ∧
    ((held tr e k n x).scan (min k Q) (e j).val).2 ≤ 3 ∧
    y.word = List.ofFn (tr.lane (session M q)).1.word ∧
    Exact y v ((tr.base n).book i).n ∧ charged y = 11+6*Nat.log 2 v ∧
      charged y ≤ 11+6*Nat.clog 2 ((tr.base n).book i).n

theorem off (le : n ≤ Q)
    (stored : Stored tr e n x ((tr.base n).state.hist.inbox x) s)
    (got : i ∈ (tr.base n).state.hist.inbox x)
    (skip : ¬ (((tr.base n).state.hist.event i).row.isSome ∧
      Active (tr.base n).state.hist.dag (tr.base n).state.hist.event
        ((tr.base n).state.hist.dag.atEvent i) x)) (k : ℕ) :
    evaluate p tr s e n i x k = none := by
  obtain ⟨cell,found,live,same,_⟩ := stored.localAt i got
  rw [evaluate,Site.openAt,found,Option.bind_some,live]
  split
  · rename_i row
    have mem := (tr.base n).state.hist.sub x got
    obtain ⟨_,coh⟩ := D1Reset.OnTrace.invariant tr x n le i mem
    have missing : (D1Reset.OnTrace.history tr x n i).mark = none := by
      cases hit : (D1Reset.OnTrace.history tr x n i).mark with
      | none => rfl
      | some u => exact (skip ⟨row,coh.active.mp ⟨u,hit⟩⟩).elim
    exact no_member _ _ _ _ (same.mark.trans missing)
  rfl

theorem processed (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (unique : Address.Distinct e (tr.base n).state.hist.seen)
    (stored : Stored tr e n x ((tr.base n).state.hist.inbox x) s)
    (got : i ∈ (tr.base n).state.hist.inbox x) (k : ℕ) :
    Outcome p tr e n i x k (evaluate p tr s e n i x k) := by
  have mem := (tr.base n).state.hist.sub x got
  have spec := D1Correct.actual_iff p tr le mem x k
  by_cases live : ((tr.base n).state.hist.event i).row.isSome ∧
      Active (tr.base n).state.hist.dag (tr.base n).state.hist.event
        ((tr.base n).state.hist.dag.atEvent i) x
  · obtain ⟨j,b,q,v,ok,all⟩ :=
      session_read p tr ordinary honest le unique stored got live.1 live.2
    obtain ⟨_,cost,answer,ref,clamp,budget⟩ := all k
    have eq := answer.received got
    rw [← eq,Option.isSome_map] at spec
    refine ⟨eq,ref,clamp,spec,?_⟩
    intro y returned
    have young := (spec.mp (by rw [returned]; rfl)).2.2.2
    obtain ⟨t,res,word,work⟩ := budget young
    have same := Option.some.inj (res.symm.trans returned)
    subst t
    have old := D1Correct.full_keeps mem ok.result.key
    rw [Retention.keep,Finset.mem_sort] at old
    obtain ⟨c,_,born,sent⟩ := (tr.sound n le).old
      ((tr.base n).state.hist.sub x (Finset.mem_filter.mp old).1)
    exact ⟨j,c,q,v,ok.registered.birth,born,ok.result.key,cost,word,work⟩
  have missing := off p tr le stored got live k
  have no : ¬ Recover.qualifies k (tr.base n).state.hist i x :=
    fun h ↦ live ⟨h.2.1,h.2.2.1⟩
  have blank : Recover.actual p z k tr.lane (tr.step n).value.app.data i x = none :=
    Option.not_isSome_iff_eq_none.mp (fun h ↦ no (spec.mp h))
  obtain ⟨ref,clamp,_,_⟩ := references p tr k le i x
  rw [missing]
  exact ⟨blank.symm,(ref.trans blank).symm,(clamp.symm.trans (ref.trans blank)).symm,
    iff_of_false (by decide) no,fun _ h ↦ by contradiction⟩

end BeeKEMVariants.Dynamic.D1Access
