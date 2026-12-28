module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireDecision

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1ReadWire
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Heap Birth Stage Roster
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open D1Access D1Traverse D1Wire
variable {Q M n i j v z k : ℕ} {b q l : Fin Q} {x : Fin M} {A : Type}
  {P : ℕ → Suite} {bits : ℕ → ℕ} {W : Wire P} {S : Setup P bits}
  {m t r : ℕ → ℕ} {e : ℕ → Fin Q}
variable (p : Frontier.Inputs S W m t r)
  (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
  {X : Embedding.Draws S z (Q*(M+1))}
  {h : D1Traverse.Arrays Q M (P z).PK (Bits (bits z))}
  {hdr : D1Reset.Header Q M}
variable {a : Variants.C1.Event (Fin M)} {order : Fin Q → List ℕ} {u : Fin Q}
  {code : Code Word}
open ScalarTransfer.KeyLaw UniformEntry

variable {f : Codec.Field code} {group : Word} {tags : Meta.Tags M} {reader : Reader M}

def Checked (X : Embedding.Draws S z (Q*(M+1))) (f : Codec.Field code)
    (x : Fin M) (order : Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) (k : ℕ)
    (group : Word) (tags : Meta.Tags M) (auth : Meta.Auth M) :=
  let bs := inputs p tr X code group tags x order n
  let xs := delivered p tr X code group tags x order n
  let fn := verify x f (bits z) group auth
  let r := monitor x pos k fn bs
  let approved := Approved tr W code group tags x order auth n
  let size := ((tr.base n).state.hist.inbox x).card
  Reading fn xs r ∧
    r.value = load x pos k (authenticated x f (bits z) group auth) bs ∧
    (r.value.isSome = true ↔ approved) ∧
    (approved → r.value = some (state tr W x order n pos k) ∧ r.calls = size) ∧
    (¬ approved → r.value = none) ∧ r.calls ≤ size ∧
    r.steps ≤ 8000*(xs.map List.length).sum + 24*size

theorem Delivery.history (d : Delivery p tr X f) (le : n ≤ Q) (sched : Schedule tr x order n)
    (pos : 0 < Q) (k : ℕ) (group : Word) (tags : Meta.Tags M) (auth : Meta.Auth M) :
    Checked p tr X f x order n pos k group tags auth := by
  let bs := inputs p tr X code group tags x order n
  let fn := verify x f (bits z) group auth
  let r := monitor x pos k fn bs
  let xs := delivered p tr X code group tags x order n
  obtain ⟨eq,one⟩ := available_iff p tr d.publications le sched group tags auth
  have measured : Reading fn xs r := (monitored x pos k fn bs).reading one
  have good := measured.possible.trans eq
  have same : r.value = load x pos k (authenticated x f (bits z) group auth) bs :=
    monitor_eq x pos k fn bs
  have size : xs.length = ((tr.base n).state.hist.inbox x).card :=
    (d.decoding le sched group tags).2
  refine ⟨measured,same,good,?_,?_,measured.count.trans_eq size,?_⟩
  · intro yes
    exact ⟨same.trans ((d.prepared le sched pos k group tags).verified auth yes),
      (measured.complete (good.mpr yes)).trans size⟩
  · intro no
    have miss := mt good.mp no
    simpa using miss
  dsimp only [xs] at size
  rw [← size]
  exact measured.cost

end BeeKEMVariants.Dynamic.D1ReadWire
