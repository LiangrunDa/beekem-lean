module

public import Proofs.BeeKEMVariants.D1.Paths.AccessCounter
public import Proofs.BeeKEMVariants.D1.Paths.AccessArrival

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Access
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
open D1Traverse

structure Device (Q M : ℕ) (α β γ : Type) where
  names : Directory Q M
  records : Site Q M α γ
  privateKeys : Wallet Q β

def Device.request (dev : Device Q M (P z).PK (P z).SK (Bits (bits z)))
    (W : Wire P) (C : Local) (encode : (P z).SK → Word)
    (name : Label M) (k : ℕ) : Option Run :=
  (dev.names.find name).bind fun id ↦
    dev.records.openAt (z := z) W C encode id dev.privateKeys k

def namedCost (y : Run) := charged y + 1

noncomputable section
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {order : Fin Q → List ℕ}

def device (e : ℕ → Fin Q) (x : Fin M) (order : Fin Q → List ℕ) (n k : ℕ) :
    Device Q M (P z).PK (P z).SK (Bits (bits z)) :=
  ⟨directory tr e order n,station tr e x order n,held tr e k n x⟩

def openName (e : ℕ → Fin Q) (x : Fin M) (order : Fin Q → List ℕ) (n k : ℕ)
    (name : Label M) :=
  (device tr e x order n k).request (z := z) W p.program (message S z) name k

theorem physical (le : n ≤ Q) (sched : Schedule tr x order n)
    (got : i ∈ (tr.base n).state.hist.inbox x) (e : ℕ → Fin Q) (k : ℕ) :
    openName p tr e x order n k (Head.LocalName.address (tr.base n).state i) =
      evaluate p tr (station tr e x order n) e n i x k := by
  rw [openName,Device.request]
  dsimp only [device]
  rw [(indexed e le sched).found i got]
  rfl

theorem positive (le : n ≤ Q) (got : i ∈ (tr.base n).state.hist.inbox x) : 0 < Q := by
  obtain ⟨q,_⟩ := origin (tr := tr) le ((tr.base n).state.hist.sub x got)
  exact q.pos

theorem by_name (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (sched : Schedule tr x order n)
    (got : i ∈ (tr.base n).state.hist.inbox x) :
    let e := allocation tr x order n (positive tr le got)
    let name := Head.LocalName.address (tr.base n).state i
    (directory tr e order n).find name = some (e i) ∧
    ∀ k, Outcome p tr e n i x k (openName p tr e x order n k name) := by
  intro e name
  refine ⟨(indexed e le sched).found i got,?_⟩
  intro k
  have unique := distinct le sched (positive tr le got)
  have zero := allocation_zero tr x order n (positive tr le got)
  rw [show name = _ from rfl,physical p tr le sched got]
  exact processed p tr ordinary honest le unique (running le unique zero sched) got k

variable {p tr} {res : Option Run}

theorem Outcome.time (ok : Outcome p tr e n i x k res) {out : Run} (hit : res = some out) :
    ∃ v, Exact out v ((tr.base n).book i).n ∧ namedCost out = 12+6*Nat.log 2 v ∧
      namedCost out ≤ 12+6*Nat.clog 2 ((tr.base n).book i).n := by
  obtain ⟨_,_,_,v,_,_,_,_,_,spec,price,limit⟩ := ok.success _ hit
  exact ⟨v,spec,by rw [namedCost]; omega,by rw [namedCost]; omega⟩

end
end BeeKEMVariants.Dynamic.D1Access
