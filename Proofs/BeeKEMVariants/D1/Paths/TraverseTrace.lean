module

public import Proofs.BeeKEMVariants.D1.Paths.TraverseDelivery
public import Proofs.BeeKEMVariants.D1.Paths.TraverseInstall

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Traverse
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)

variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ}

def process (C : Local) (W : Wire P) (z : ℕ)
    (cache : Cache Q M (P z).PK (Bits (bits z))) (i : ℕ) (q : Fin Q)
    (batch : Patch (P z).PK (Bits (bits z))) (wallet : ℕ → Option Word)
    (f : D1Reset.Header Q M) :=
  let saved := store cache i q batch
  (saved,run C z (source W z saved i) wallet f)

noncomputable section
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {cache : Cache Q M (P z).PK (Bits (bits z))}
  {wallet : ℕ → Option Word}

structure Ready (cache : Cache Q M (P z).PK (Bits (bits z))) (n i : ℕ)
    (mem : i ∈ (tr.base n).state.hist.seen) (x : Fin M) (j : ℕ) (b q : Fin Q) (v : ℕ) :
    Prop where
  result : D1Correct.Result p z tr.lane (tr.step n).value.app.data i mem x j b q v
  row : ((tr.base n).state.hist.event i).row.isSome
  located : AtLeaf (D1Reset.OnTrace.history tr x n i).header ((tr.base n).book i) v j
  registered : Registered tr cache n i q
  align : Aligned (source W z (installed tr cache n i q) i)
    ((tr.base n).book i).nodes ((tr.base n).book i).n
    (SliceAt W z (tr.step n).value.app.data i)

theorem from_delivery (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (row : ((tr.base n).state.hist.event i).row.isSome)
    (old : Covers cache tr.flags (Recover.messages tr n) ((tr.base n).state.hist.dag.past i))
    (d : D1Correct.Delivery p z tr.lane (tr.step n).value.app.data i mem x) :
    ∃ j b q v, Ready p tr cache n i mem x j b q v := by
  obtain ⟨j,b,q,v,result⟩ := d
  obtain ⟨l,coh⟩ := D1Reset.OnTrace.invariant tr x n le i mem
  have reg := register tr le mem row result.path.target old
  exact ⟨j,b,q,v,result,row,locate result coh,reg,aligned tr W le mem row reg.ready⟩

theorem prepared (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (mem : i ∈ (tr.base n).state.hist.seen)
    (row : ((tr.base n).state.hist.event i).row.isSome)
    (active : (D1Correct.historical (tr.base n).state.hist i).Member x)
    (old : Covers cache tr.flags (Recover.messages tr n) ((tr.base n).state.hist.dag.past i)) :
    ∃ j b q v, Ready p tr cache n i mem x j b q v :=
  from_delivery p tr le mem row old (D1Correct.updates p tr ordinary honest le mem row active)

variable {p tr} {mem : i ∈ (tr.base n).state.hist.seen}

theorem Ready.full (ok : Ready p tr cache n i mem x j b q v)
    (resident : wallet j = WalletAt S z tr.lane (tr.step n).value.app.data x .all j) :
    ∃ u, (process p.program W z cache i q (Recover.messages tr n i) wallet
      (D1Reset.OnTrace.history tr x n i).header).2 = some u ∧
      u.word = List.ofFn (tr.lane (session M q)).1.word ∧ Exact u v ((tr.base n).book i).n := by
  have key := resident.trans
    (D1Correct.hold_lookup (S := S) (d := tr.lane) ok.result.path.source x .all)
  exact open_result ok.result ok.located ok.align
    (key.trans (ite_eq_left (D1Correct.full_keeps mem ok.result.key)))

theorem Ready.window (ok : Ready p tr cache n i mem x j b q v)
    (resident : wallet j = WalletAt S z tr.lane (tr.step n).value.app.data x (.last k) j) :
    let out := (process p.program W z cache i q (Recover.messages tr n i) wallet
      (D1Reset.OnTrace.history tr x n i).header).2
    (D1Recovery.age (tr.base n).state.hist i x < k →
      ∃ u, out = some u ∧ u.word = List.ofFn (tr.lane (session M q)).1.word ∧
        Exact u v ((tr.base n).book i).n) ∧
    (k ≤ D1Recovery.age (tr.base n).state.hist i x → out = none) ∧
    (if i ∈ (tr.base n).state.hist.inbox x then out.map Run.value else none) =
      Recover.actual p z k tr.lane (tr.step n).value.app.data i x :=
  let h := D1Traverse.window ok.result ok.located ok.align resident
  ⟨h.1,h.2,actual_eq ok.result ok.row ok.located ok.align resident⟩

end
end BeeKEMVariants.Dynamic.D1Traverse
