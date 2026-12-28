module

public import Proofs.BeeKEMVariants.D1.Paths.ReadWireReplay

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

theorem physical_space (W : Wire P) (le : n ≤ Q) (sched : Schedule tr x order n)
    (pos : 0 < Q) (k : ℕ) :
    Space (state tr W x order n pos k).device k (D1Ring.personal tr n x).card := by
  have sizes := device_space tr le sched pos k
  let s := home tr x order n pos k
  have spec : Space s.device k (D1Ring.personal tr n x).card := sizes
  change Space (deviceView (W.pk z) List.ofFn s.device) _ _
  refine ⟨spec.names,spec.headers,?_,?_,spec.tags,?_,spec.width,spec.cells⟩
  · dsimp only [deviceView,archive,project]
    rw [Array.size_map,spec.parents]
  · dsimp only [deviceView,archive,project]
    rw [Array.size_map,spec.sessions]
  dsimp only [Device.indexCells,deviceView,archive,project]
  rw [Array.size_map,Array.size_map]
  exact spec.total

def Existing (x : Fin M) (order : Fin Q → List ℕ) (n : ℕ) (pos : 0 < Q) (k : ℕ) :=
  let s := state tr W x order n pos k
  let e := allocation tr x order n pos
  ∀ i ∈ (tr.base n).state.hist.inbox x, ∃ r,
    inspect s.device p.program z (message S z) (labelAt tr n i) k = some r ∧
      Outcome p tr e n i x k r.out ∧ Billed ((tr.base n).book i).n r.out r

theorem existing (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (sched : Schedule tr x order n) (pos : 0 < Q) (k : ℕ) :
    Existing p tr x order n pos k := by
  intro i got
  have answer := checked p tr ordinary honest le sched got k
  obtain ⟨r,eq,cost⟩ := answer.billed
  refine ⟨r,?_,?_,?_⟩
  · change inspect (deviceView (W.pk z) List.ofFn (home tr x order n pos k).device) _ z _ _ k = _
    rw [inspect_eq]
    exact eq
  · rw [cost.output]
    exact answer.answer
  rw [cost.output]
  exact cost

structure Prepared (X : Embedding.Draws S z (Q*(M+1))) (f : Codec.Field code)
    (group : Word) (tags : Meta.Tags M) (x : Fin M) (order : Fin Q → List ℕ)
    (n : ℕ) (pos : 0 < Q) (k : ℕ) : Prop where
  original : load x pos k (D1ReadWire.original x f (bits z))
    (inputs p tr X code group tags x order n) = some (state tr W x order n pos k)
  verified : ∀ auth : Meta.Auth M, Approved tr W code group tags x order auth n →
    load x pos k (authenticated x f (bits z) group auth) (inputs p tr X code group tags x order n)
      = some (state tr W x order n pos k)
  space : Space (state tr W x order n pos k).device k (D1Ring.personal tr n x).card
  access : Existing p tr x order n pos k

theorem prepare (all : Published p tr X f)
    (ordinary : tr.π = Embedding.primitive S z) (honest : tr.lane = Recover.lane S z X)
    (le : n ≤ Q) (sched : Schedule tr x order n) (pos : 0 < Q) (k : ℕ)
    (group : Word) (tags : Meta.Tags M) :
    Prepared p tr X f group tags x order n pos k :=
  ⟨replay p tr le sched (available p tr all sched group tags) pos k,
    fun _ ok ↦ replay p tr le sched (authorized p tr all sched ok) pos k,
    physical_space tr W le sched pos k,existing p tr ordinary honest le sched pos k⟩

end BeeKEMVariants.Dynamic.D1ReadWire
