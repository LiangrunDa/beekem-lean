module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseCharge

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {cache : Cache Q M (P z).PK (Bits (bits z))}
  {wallet : ℕ → Option Word}
  {h : Arrays Q M (P z).PK (Bits (bits z))} {u : Fin Q}
  {e : ℕ → Fin Q} {hdr : D1Reset.Header Q M}

theorem receipt (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (hit : (tr.idx u).plan (tr.cmd u) = .receive x i)
    (row : ((tr.idx u).state.hist.event i).row.isSome)
    (member : Active (tr.idx u).state.hist.dag (tr.idx u).state.hist.event
      ((tr.idx u).state.hist.dag.atEvent i) x)
    (past : (tr.idx u).state.hist.dag.past i ⊆ (tr.idx u).state.hist.inbox x)
    (unique : Address.Distinct e (tr.idx u).state.hist.seen)
    (old : Covers (Address.project tr.flags e h.cache) tr.flags (Recover.messages tr u.val)
      ((tr.idx u).state.hist.inbox x))
    (valid : h.valid)
    (same : Address.Same tr.flags e (D1Reset.OnTrace.history tr x u.val i).header hdr) :
    ∃ j b q v, j ∈ (tr.base u.val).state.hist.seen ∧
      Ready p tr (Address.project tr.flags e h.cache) (u.val+1) i (arrival tr hit).seen
        x j b q v ∧
      ∀ k (keys : Array (Option Word)),
        get keys (e j).val = WalletAt S z tr.lane (tr.step u.val).value.app.data x (.last k) j →
        let xs := Recover.messages tr u.val i
        let out := h.accept (z := z) p.program W (e i) xs (get keys) hdr
        let g := (tr.base (u.val+1)).state.hist
        out.1.valid ∧ Covers (Address.project tr.flags e out.1.cache) tr.flags
          (Recover.messages tr (u.val+1)) (g.inbox x) ∧
        out.2.map Run.value = Recover.actual p z k tr.lane (tr.step (u.val+1)).value.app.data i x ∧
        (D1Recovery.age g i x < k →
          ∃ r, out.2 = some r ∧ r.word = List.ofFn (tr.lane (session M q)).1.word ∧
            Charge xs ((tr.base (u.val+1)).book i) v (D1Wire.forked tr q (g.event i)) r) ∧
        (k ≤ D1Recovery.age g i x → out.2 = none) := by
  have arr := arrival tr hit
  have row' : ((tr.base (u.val+1)).state.hist.event i).row.isSome := by
    rw [arr.next]
    exact row
  have active : (D1Correct.historical (tr.base (u.val+1)).state.hist i).Member x := by
    rw [arr.next]
    exact D1Correct.member_iff.mpr member
  have saved : Covers (Address.project tr.flags e h.cache) tr.flags
      (Recover.messages tr (u.val+1)) ((tr.base (u.val+1)).state.hist.dag.past i) := by
    rw [arr.next,arr.same]
    exact old.mono past
  obtain ⟨j,b,q,v,ok⟩ := prepared p tr ordinary honest u.isLt arr.seen row' active saved
  have slot := D1Correct.full_keeps arr.seen ok.result.key
  have seen : j ∈ (tr.base u.val).state.hist.seen := by
    have h := (tr.base (u.val+1)).state.hist.sub x
      (Finset.mem_filter.mp ((Finset.mem_sort _).mp slot)).1
    rw [arr.next,tr.old] at h
    exact h
  have sub : insert i ((tr.idx u).state.hist.inbox x) ⊆ (tr.idx u).state.hist.seen :=
    Finset.insert_subset arr.prior ((tr.idx u).state.hist.sub x)
  have within : Address.Distinct e (insert i ((tr.idx u).state.hist.inbox x)) :=
    fun a ha l hl ↦ unique a (sub ha) l (sub hl)
  refine ⟨j,b,q,v,seen,ok,?_⟩
  intro k keys resident
  obtain ⟨vld,covers,answer,actual⟩ :=
    arr.station (wallet := get keys) past within old valid ok same resident
  refine ⟨vld,covers,actual,?_,answer.2.1⟩
  intro young
  obtain ⟨r,output,word,count⟩ := answer.1 young
  have charged := ok.charge count
  rw [arr.same] at charged
  exact ⟨r,output,word,charged⟩

end BeeKEMVariants.Dynamic.D1Traverse
