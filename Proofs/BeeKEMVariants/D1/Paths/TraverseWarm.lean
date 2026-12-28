module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseResident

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
  {h : Arrays Q M (P z).PK (Bits (bits z))}

variable {p tr} {mem : i ∈ (tr.base n).state.hist.seen}

def Answer (v : ℕ) (q : Fin Q) (u : Option Run) (k : ℕ) (n i : ℕ) (x : Fin M)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (p : Frontier.Inputs S W m t r) :=
  let g := (tr.base n).state.hist
  let w := (tr.base n).book i
  (D1Recovery.age g i x < k →
    ∃ out, u = some out ∧ out.word = List.ofFn (tr.lane (session M q)).1.word ∧
      Exact out v w.n) ∧
  (k ≤ D1Recovery.age g i x → u = none) ∧
  (if i ∈ g.inbox x then u.map Run.value else none) =
    Recover.actual p z k tr.lane (tr.step n).value.app.data i x

theorem Ready.physical (ok : Ready p tr h.cache n i mem x j b q v)
    (valid : h.valid)
    (resident : wallet j = WalletAt S z tr.lane (tr.step n).value.app.data x (.last k) j) :
    let out := h.receive (z := z) p.program W i q (Recover.messages tr n i) wallet
      (D1Reset.OnTrace.history tr x n i).header
    out.1.valid ∧ Covers out.1.cache tr.flags (Recover.messages tr n)
      ((tr.base n).state.hist.dag.atEvent i) ∧ Answer v q out.2 k n i x tr p := by
  obtain ⟨vld,eq,res⟩ := Arrays.receive_ok valid ok.registered.birth p.program W
    (Recover.messages tr n i) wallet (D1Reset.OnTrace.history tr x n i).header
  refine ⟨vld,?_,?_⟩
  · rw [eq]
    exact ok.registered.ready
  rw [res]
  exact ok.window resident

theorem Ready.cached (ok : Ready p tr h.cache n i mem x j b q v)
    (le : n ≤ Q)
    (all : Covers h.cache tr.flags (Recover.messages tr n) ((tr.base n).state.hist.dag.atEvent i))
    (resident : wallet j = WalletAt S z tr.lane (tr.step n).value.app.data x (.last k) j) :
    let out := h.read (z := z) p.program W i wallet (D1Reset.OnTrace.history tr x n i).header
    Answer v q out k n i x tr p := by
  have agree := aligned tr W le mem ok.row all
  have hwin := D1Traverse.window ok.result ok.located agree resident
  exact ⟨hwin.1,hwin.2,actual_eq ok.result ok.row ok.located agree resident⟩

theorem Answer.received {u : Option Run}
    (answer : Answer v q u k n i x tr p)
    (got : i ∈ (tr.base n).state.hist.inbox x) :
    u.map Run.value = Recover.actual p z k tr.lane (tr.step n).value.app.data i x := by
  exact (ite_eq_left got).symm.trans answer.2.2

end BeeKEMVariants.Dynamic.D1Traverse
