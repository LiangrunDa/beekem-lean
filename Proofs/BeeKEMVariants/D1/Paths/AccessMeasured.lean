module

public import Proofs.BeeKEMVariants.D1.Paths.AccessBilled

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
variable {order : Fin Q → List ℕ}

theorem metered (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (unique : Address.Distinct e (tr.base n).state.hist.seen)
    (stored : Stored tr e n x ((tr.base n).state.hist.inbox x) s)
    (got : i ∈ (tr.base n).state.hist.inbox x) (k : ℕ)
    {cell : Entry Q M} (found : s.entry (e i) = some cell) :
    ∃ u, measure (held tr e k n x) (min k Q) (message S z) p.program z
        (source W z s.packets.cache (e i).val) cell = some u ∧
      Billed ((tr.base n).book i).n (evaluate p tr s e n i x k) u := by
  obtain ⟨u,atCell,live,same,_⟩ := stored.localAt i got
  have equal := Option.some.inj (atCell.symm.trans found)
  subst u
  by_cases row : ((tr.base n).state.hist.event i).row.isSome
  case neg =>
    have dead : ¬cell.live := fun h ↦ row (live.symm.trans h)
    rw [measure,ite_eq_right dead,off p tr le stored got (fun h ↦ row h.1) k]
    exact ⟨_,rfl,skip_ok _ 2 (by decide)⟩
  have mem := (tr.base n).state.hist.sub x got
  have hasRow : cell.live := live.trans row
  by_cases active : Active (tr.base n).state.hist.dag (tr.base n).state.hist.event
      ((tr.base n).state.hist.dag.atEvent i) x
  case neg =>
    obtain ⟨_,coh⟩ := D1Reset.OnTrace.invariant tr x n le i mem
    have missing : (D1Reset.OnTrace.history tr x n i).mark = none := by
      cases hit : (D1Reset.OnTrace.history tr x n i).mark with
      | none => rfl
      | some u => exact (active (coh.active.mp ⟨u,hit⟩)).elim
    rw [measure,ite_eq_left hasRow,same.mark.trans missing,
      off p tr le stored got (fun h ↦ active h.2) k]
    exact ⟨_,rfl,skip_ok _ 3 (by decide)⟩
  obtain ⟨j,b,q,v,ok,all⟩ := session_read p tr ordinary honest le unique stored got row active
  have whereAt := located hasRow ok.located same
  have answer := (all k).2.2.1
  by_cases young : D1Recovery.age (tr.base n).state.hist i x < k
  · obtain ⟨y,op,_,count⟩ := answer.1 young
    rw [op]
    rw [evaluate,Site.openAt,found,Option.bind_some,ite_eq_left hasRow,Arrays.read] at op
    exact ⟨_,whereAt.success op,opened_ok count⟩
  rw [answer.2.1 (Nat.le_of_not_gt young)]
  obtain ⟨_,_,resident,reads⟩ := member_read tr S k le unique mem ok.result.key
  have key := resident.trans
    (D1Correct.hold_lookup (S := S) (d := tr.lane) ok.result.path.source x (.last k))
  have stale := mt (D1Correct.last_keeps mem ok.result.key k).mp young
  have miss := key.trans (ite_eq_right stale)
  have depth : Nat.log 2 v ≤ Nat.clog 2 ((tr.base n).book i).n := by
    simpa only [Heap.length] using Heap.depth (Heap.leaf_iff.mp ok.located.leaf).2
  exact ⟨_,whereAt.expired miss _ _ _,expired_ok reads depth⟩

end BeeKEMVariants.Dynamic.D1Access
