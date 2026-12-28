module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialHandle

@[expose] public section

namespace Proofs.BeeKEM.Variants.C1.ChainMaterial

open BeeKEMVariants Security Head.LocalName
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic BeeKEMVariants.Dynamic.Stage D1Wire

variable {Q M z : ℕ} {q b : Fin Q} {a x : Fin M} {e : Event (Fin M)} {i n : ℕ}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P} {A : Type}
    (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))} {k : Code Word}

namespace Local

variable {B j : ℕ} {u : Request (Fin M)} {group auth : Word} {out : Work Word}
    {main aux : Meta.Tags M}

structure Rolling (B : ℕ) (q : Fin Q) (x : Fin M) : Prop where
  directory : let out := (store tr q.val x).applyAll (batch tr q x)
              out.1 = some (store tr (q.val+1) x) ∧
              out.2 ≤ 54 * Directory.Archive.charged (incoming tr q x) + 1 ∧
              (batch tr q x).length = HotWire.committed tr q x
  paid : Paid B (storage tr B q.val x) (Material.marks (tr.idx q).state x)
  rollback : (∀ i, (tr.idx q).plan (tr.cmd q) ≠ .receive x i) →
    bought tr (q.val+1) x = bought tr q.val x
  accepts : ∀ i, (tr.idx q).plan (tr.cmd q) = .receive x i →
    ∃ b u e, Home.Origin tr q.val i b u e ∧
      bought tr (q.val+1) x = trial tr q.val x b e
  charged : let z := storage tr B q.val x
            Material.changes z (Material.writes tr q x) = 2 * HotWire.committed tr q x ∧
            (∀ i ∈ Material.writes tr q x, z.t.watch i = ∅) ∧
            z.t.debt (Material.marks (tr.idx q).state x) =
              z.t.debt (Material.marks (tr.base (q.val+1)).state x) ∧
            Material.used B z (Material.marks (tr.idx q).state x) =
              Material.used B z (Material.marks (tr.base (q.val+1)).state x)

structure Prefix (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (B n : ℕ)
    (group : Word) (main : Meta.Tags M) : Prop where
  start : ∀ x, store tr 0 x = empty M
  rolling : ∀ q : Fin Q, q.val < n → ∀ x, Rolling tr B q x
  send : ∀ b : Fin Q, b.val < n → ∀ e, tr.Posted b e →
    (Bare (Meta.causal tr b e) → Invoice p tr X k B group main b e b e.author) ∧
    (¬forked tr b e → Invoice p tr X k B group main b e b e.author)
  receive : ∀ q : Fin Q, q.val < n → ∀ x i, (tr.idx q).plan (tr.cmd q) = .receive x i →
    Home.Ordinary tr q x i →
    ∃ b u e, Home.Origin tr q.val i b u e ∧
      tr.cmd q = .inr (.deliver e.author (Home.address tr b e) x) ∧
      (Bare (Meta.causal tr b e) → Ordinary p tr X k B group main q b x i e) ∧
      (¬forked tr b e → Ordinary p tr X k B group main q b x i e)
  deliver : ∀ q : Fin Q, q.val < n → ∀ a j x, tr.cmd q = .inr (.deliver a j x) →
    Delivery p tr X k B group main q a j x

theorem prefix_at (base : HotWire.Prefix p tr X k n group main aux)
    (wide : 0 < B) : Prefix p tr X k B n group main := by
  refine ⟨start tr,fun q _ x ↦ ⟨stored tr q x,resident_paid tr wide q x,rollback tr,
    fun _ ↦ staged tr,fresh_once tr wide q x⟩,?_,
    fun _ lt _ _ ↦ received p tr wide base lt,
    fun _ lt _ _ _ ↦ delivery p tr wide base lt⟩
  intro b lt e pub
  have make := fun h ↦ invoice p tr pub (base.send b lt _ pub) (posted tr wide pub h)
  exact ⟨make,fun single ↦ make (bare tr single)⟩

open Cslib Turing.MultiTapeTM

theorem uniform :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
    ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
      {X : Embedding.Draws S z (Q*(M+1))},
      tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X →
      ∀ n, n ≤ Q → ∀ B, 0 < B → ∀ group main aux,
        Material.Prefix p tr X (padded id (cap z)) B n group main aux ∧
        Prefix p tr X (padded id (cap z)) B n group main ∧
        (Chain tr n → ChainMaterial.Prefix p tr X (padded id (cap z)) n group main) := by
  obtain ⟨cap,time,make⟩ := ChainMaterial.uniform p
  refine ⟨cap,time,?_⟩
  intro Q M z A tr X real honest n bound B wide group main aux
  obtain ⟨fallback,linear⟩ := make tr real honest n bound B wide group main aux
  exact ⟨fallback,prefix_at p tr fallback.base wide,linear⟩

end Local

end Proofs.BeeKEM.Variants.C1.ChainMaterial
