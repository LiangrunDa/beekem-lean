module

public import Proofs.BeeKEMVariants.D1.Index.DeliveryCostBounds

@[expose] public section

namespace BeeKEMVariants.Dynamic.Delivery.Accounting

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT Stage D1Wire
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
variable {Q M z n : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {A : Type}
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {W : Wire P} {key : Code Word}
    {group : Word} {main aux : Meta.Tags M}

structure Site (M : ℕ) where
  auth : Meta.Auth M
  fee : Fee M
  memory : Directory.Memory
  folders : ℕ → Directory.Heap
  cells : Directory.Handle → Option (Directory.Record M Unit)
  files : Directory.Handle → Option (Original M)

def Site.start (s : Site M) := Store.empty s.memory s.folders s.cells s.files

def Site.result (s : Site M) (y : Fin M) (f : Codec.Field key) (b : ℕ)
    (group : Word) (us : List Word) :=
  run y f b s.auth s.fee group s.start us

variable (sites : Finset (Fin M)) (us : Fin M → List Word) (dev : Fin M → Site M)

def Legit (pool : Frame M → Prop) (group : Word) :=
  ∀ y ∈ sites, ∀ u ∈ us y, Authenticated pool y (dev y).auth group u

def receive (f : Codec.Field key) (b : ℕ) (group : Word) :=
  ∑ y ∈ sites, ((dev y).result y f b group (us y)).total

def verify (f : Codec.Field key) (b : ℕ) (group : Word) :=
  ∑ y ∈ sites, ((dev y).result y f b group (us y)).inside

def checks (f : Codec.Field key) (b : ℕ) (group : Word) :=
  ∑ y ∈ sites, ((dev y).result y f b group (us y)).checks

structure Receipts (pool : Frame M → Prop) (f : Codec.Field key) (b : ℕ)
    (group : Word) : Prop where
  atSite : ∀ y ∈ sites, Network y f b (dev y).auth (dev y).fee group pool
    (dev y).start (us y)
  count : checks sites us dev f b group = ∑ y ∈ sites, (us y).length
  time : receive sites us dev f b group ≤
    8151 * traffic sites us + 3 * sites.card + verify sites us dev f b group

theorem receipts (p : Frontier.Inputs S W m t r) (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (ok : ∀ v : UniformEntry.Seed S z, key.ok (W.pk z (ScalarTransfer.KeyLaw.generate S z v).1))
    (raw : key.raw = id) (pos : 0 < key.width + bits z) (f : Codec.Field key)
    (legit : Legit sites us dev (Meta.Produced tr W n key group main aux) group) :
    Receipts sites us dev (Meta.Produced tr W n key group main aux) f (bits z) group := by
  have localRun (y : Fin M) (mem : y ∈ sites) :=
    network tr p ordinary honest raw ok pos f (dev y).fee (dev y).memory
      (dev y).folders (dev y).cells (dev y).files (legit y mem)
  refine ⟨localRun,?_,?_⟩
  · apply Finset.sum_congr rfl
    intro y mem
    obtain ⟨_,report⟩ := (localRun y mem).received
    exact report.count
  calc
    _ ≤ ∑ y ∈ sites, (8151 * lengthBits (us y) + 3 +
        ((dev y).result y f (bits z) group (us y)).inside) := by
      apply Finset.sum_le_sum
      intro y mem
      obtain ⟨_,report⟩ := (localRun y mem).received
      exact report.time.trans_eq (congrArg _ report.inside.symm)
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
        Finset.sum_const,smul_eq_mul,Nat.mul_comm _ 3]
      rfl

end BeeKEMVariants.Dynamic.Delivery.Accounting
