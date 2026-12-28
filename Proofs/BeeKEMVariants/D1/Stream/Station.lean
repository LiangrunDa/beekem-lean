module

public import Proofs.BeeKEMVariants.D1.Paths.AccessExpired
public import Proofs.BeeKEMVariants.D1.Protocol.MaterialTrace
public import Proofs.BeeKEMVariants.D1.Stream.Account

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

open D1Wire D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry
open Cslib Turing.MultiTapeTM

variable (p : Inputs S W m t r) (x : Fin M) (c : Client M (P z).PK (P z).SK (Bits (bits z)) A)
    (k : ℕ)
    (X : Embedding.Draws S z (Q*(M+1))) (I : Addr Q M → Bits (bits z))

open D1Access

structure LocalRun (key : Code Word) : Prop where
  material : let tr := Play.actual z x c X k (Play.threshold Q M false) I
    ∀ B : ℕ, 0 < B → ∀ n ≤ Q, ∀ group main aux,
      Material.Prefix p tr X key B n group main aux
  table : let tr := Play.actual z x c X k (Play.threshold Q M false) I
    ∀ pos : 0 < Q, ∀ n ≤ Q, D1Access.Prefix p tr (chronological tr) n pos
  history : let tr := Play.actual z x c X k (Play.threshold Q M false) I
    ∀ (n : ℕ) (bound : n ≤ Q) (y : Fin M) (i : ℕ)
      (hit : i ∈ (tr.base n).state.hist.inbox y) (window : ℕ),
      let pos := positive tr bound hit
      let ord := chronological tr
      D1Access.Checked p tr (positions tr ord n pos y) y (ord y) n window i
  process : let tr := Play.actual z x c X k (Play.threshold Q M false) I
    ∀ y i (b : Fin Q), (tr.idx b).plan (tr.cmd b) = .receive y i →
      (tr.idx b).state.hist.dag.past i ⊆ (tr.idx b).state.hist.inbox y →
      ∃ j, D1Access.Origin tr (b.val+1) i j ∧ ∀ window, ∃ meter,
        D1Access.Report p tr y (chronological tr y) b j i window meter

theorem assemble_station {key : Code Word} (raw : key.raw = id)
    (valid : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1)) :
    LocalRun p x c k X I key := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  constructor
  · intro _ B wide n bound group main aux
    exact Material.prefix_at p tr (X:=X) wide rfl rfl raw valid n bound group main aux
  · intro _ pos n le
    exact D1Access.assembled p tr (X:=X) rfl rfl le (canonical_schedule tr _) pos
  · intro _ n le y i hit window
    exact (D1Access.inspected p tr (X:=X) rfl rfl le hit).2 window
  · intro _ y i b got past
    exact (D1Access.report p tr (X:=X) rfl rfl got past).2

end BeeKEMVariants.Dynamic.Stream
end
