module

public import Proofs.BeeKEMVariants.D1.Paths.AccessSpace
public import Proofs.BeeKEMVariants.D1.Paths.AccessMeasured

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

def measured (e : ℕ → Fin Q) (x : Fin M) (order : Fin Q → List ℕ) (n k i : ℕ) :=
  (device tr e x order n k).inspect (z := z) W p.program (message S z)
    (Head.LocalName.address (tr.base n).state i) k

structure Checked (e : ℕ → Fin Q) (x : Fin M) (order : Fin Q → List ℕ) (n k i : ℕ) :
    Prop where
  space : Space (device tr e x order n k) k (D1Ring.personal tr n x).card
  answer : Outcome p tr e n i x k (openName p tr e x order n k
    (Head.LocalName.address (tr.base n).state i))
  billed : ∃ u, measured p tr e x order n k i = some u ∧
    Billed ((tr.base n).book i).n (openName p tr e x order n k
      (Head.LocalName.address (tr.base n).state i)) u

theorem checked (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (sched : Schedule tr x order n)
    (got : i ∈ (tr.base n).state.hist.inbox x) (k : ℕ) :
    let e := allocation tr x order n (positive tr le got)
    Checked p tr e x order n k i := by
  intro e
  have pos := positive tr le got
  have unique := distinct le sched pos
  have stored := running le unique (allocation_zero tr x order n pos) sched
  obtain ⟨cell,found,_⟩ := stored.localAt i got
  refine ⟨device_space tr le sched pos k,(by_name p tr ordinary honest le sched got).2 k,?_⟩
  rw [physical p tr le sched got,measured,Device.inspect]
  dsimp only [device]
  rw [(indexed e le sched).found i got]
  dsimp only
  rw [found]
  exact metered p tr ordinary honest le unique stored got k found

theorem inspected (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (got : i ∈ (tr.base n).state.hist.inbox x) :
    let pos := positive tr le got
    let orders := chronological tr
    Prefix p tr orders n pos ∧
      ∀ k, Checked p tr (positions tr orders n pos x) x (orders x) n k i := by
  intro pos orders
  exact ⟨assembled p tr ordinary honest le (canonical_schedule tr n) pos,
    checked p tr ordinary honest le (scheduled tr x n) got⟩

end BeeKEMVariants.Dynamic.D1Access
