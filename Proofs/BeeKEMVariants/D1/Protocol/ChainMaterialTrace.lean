module

public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialClient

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

structure Constant (j : ℕ) (x : Fin M) : Prop where
  noOverlap : Meta.overlaps tr j = 0
  noNote : Meta.allPapers tr j = []
  files : Meta.papers tr j x = []
  rows : Material.rows (Material.log tr j x) = []
  packets : Material.packets (Material.log tr j x) = []
  count : Material.total_rows tr j x = 0
  machine : ∀ B, Material.machine tr B j x = Head.Relay.Device.base

theorem constant (line : Chain tr n) (last : n ≤ Q) (x : Fin M) : Constant tr n x := by
  have all := direct tr line last
  obtain ⟨allPapers,papers⟩ := auxiliary tr line last
  obtain ⟨rows,packets⟩ := blank tr all last x
  exact ⟨quiet tr line last,allPapers,papers x,rows,packets,(capacity tr all last 1 x).1,
    fun B ↦ (capacity tr all last B x).2⟩

structure Rolling (q : Fin Q) (x : Fin M) : Prop where
  previous : AllReady (held tr q.val x)
  number : (incoming tr q x).length = HotWire.committed tr q x
  advance : let next := (storeAt tr q.val x).applyAll (incoming tr q x)
            next.1 = some (storeAt tr (q.val+1) x) ∧
            next.2 ≤ 54 * Directory.Archive.charged (incoming tr q x) + 1

theorem init (x : Fin M) : storeAt tr 0 x = empty M := by
  rw [storeAt,Trace.base,tr.start]
  change (list tr ∅).foldl _ _ = _
  simp only [list,Finset.sort_empty,List.map_nil,List.foldl_nil]

structure Prefix (X : Embedding.Draws S z (Q*(M+1))) (k : Code Word) (n : ℕ)
    (group : Word) (main : Meta.Tags M) : Prop where
  constant : ∀ j, j ≤ n → ∀ x, Constant tr j x
  start : ∀ x, storeAt tr 0 x = empty M
  rolling : ∀ q : Fin Q, q.val < n → ∀ x, Rolling tr q x
  send : ∀ b : Fin Q, b.val < n → ∀ e, tr.Posted b e →
    Invoice p tr X k group main b e b e.author
  receive : ∀ q : Fin Q, q.val < n → ∀ x i, (tr.idx q).plan (tr.cmd q) = .receive x i →
    Home.Ordinary tr q x i → Ordinary p tr X k group main q x i
  deliver : ∀ q : Fin Q, q.val < n → ∀ a j x, tr.cmd q = .inr (.deliver a j x) →
    Delivery p tr X k group main q a j x

theorem prefix_at {group : Word} {main aux : Meta.Tags M}
    (base : HotWire.Prefix p tr X k n group main aux)
    (line : Chain tr n) (last : n ≤ Q) : Prefix p tr X k n group main := by
  refine ⟨fun _ le ↦ constant tr (back tr line le last) (le.trans last),init tr,
    fun q lt x ↦ ⟨previous tr line last lt x,(advanced tr line last lt x).2,stored tr line last lt x⟩,
    fun b lt e pub ↦ invoice p tr pub (base.send b lt e pub)
      (serial tr line lt last e) (posted tr line last lt pub),
    fun _ lt _ _ ↦ ordinary p tr base line last lt,
    fun _ lt _ _ _ ↦ delivery p tr base line last lt⟩

open Cslib Turing.MultiTapeTM

theorem uniform :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
    ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
      {X : Embedding.Draws S z (Q*(M+1))},
      tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X →
      ∀ n, n ≤ Q → ∀ B, 0 < B → ∀ group main aux,
        Material.Prefix p tr X (padded id (cap z)) B n group main aux ∧
        (Chain tr n → Prefix p tr X (padded id (cap z)) n group main) := by
  obtain ⟨cap,time,make⟩ := Material.uniform p
  refine ⟨cap,time,?_⟩
  intro Q M z A tr X real honest n bound B wide group main aux
  have fallback := make tr real honest n bound B wide group main aux
  exact ⟨fallback,fun line ↦ prefix_at p tr fallback.base line bound⟩

end Proofs.BeeKEM.Variants.C1.ChainMaterial
