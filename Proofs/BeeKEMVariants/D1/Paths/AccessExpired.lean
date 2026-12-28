module

public import Proofs.BeeKEMVariants.D1.Paths.AccessPointer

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

theorem expired (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (sched : Schedule tr x order n)
    (got : i ∈ (tr.base n).state.hist.inbox x)
    (row : ((tr.base n).state.hist.event i).row.isSome)
    (member : Active (tr.base n).state.hist.dag (tr.base n).state.hist.event
      ((tr.base n).state.hist.dag.atEvent i) x)
    (old : k ≤ D1Recovery.age (tr.base n).state.hist i x) :
    let pos := positive tr le got
    let e := allocation tr x order n pos
    ∃ d ≤ Nat.clog 2 ((tr.base n).book i).n,
      measured p tr e x order n k i = some (.expired d 2) ∧
      (Meter.expired d 2).indices = 4 ∧ (Meter.expired d 2).blocks = 7 + d := by
  intro pos e
  have unique := distinct le sched pos
  have stored := running le unique (allocation_zero tr x order n pos) sched
  obtain ⟨cell,found,live,same,_⟩ := stored.localAt i got
  obtain ⟨j,b,q,v,ok,_⟩ := session_read p tr ordinary honest le unique stored got row member
  have atLeaf := located (cell := cell) (live.trans row) ok.located same
  have pair : (held tr e k n x).scan (min k Q) (e j).val = (none,2) :=
    expired_reads tr k le sched got ok.result.key old pos
  have gone : (held tr e k n x).read (min k Q) (message S z) (e j).val = none := by
    rw [Wallet.read,pair]
    rfl
  refine ⟨Nat.log 2 v,?_,?_,rfl,by rw [Meter.blocks]; omega⟩
  · simpa only [Heap.length] using Heap.depth (Heap.leaf_iff.mp ok.located.leaf).2
  rw [measured,Device.inspect]
  dsimp only [device]
  rw [(indexed e le sched).found i got]
  dsimp only
  rw [found]
  dsimp only
  rw [atLeaf.expired gone,pair]

end BeeKEMVariants.Dynamic.D1Access
