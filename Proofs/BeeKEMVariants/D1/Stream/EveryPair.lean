module

public import Proofs.BeeKEMVariants.D1.Stream.Cold

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Charge
open D1Wire D1Wire.Meta ScalarTransfer.KeyLaw UniformEntry
variable {α β γ : Type} {q : Fin Q} {a : Variants.C1.Event (Fin M)}

variable {key : Code Word} {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
  {I : Addr Q M → Bits (bits z)}

variable (p : Inputs S W m t r) (d : Client M Word Word Word A) (x : Fin M)
    (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (X : Embedding.Draws S z (Q*(M+1)))

open D1Access

def EveryPair (f : Codec.Field key) (group : Word) (tags : Tags M) (posted : Fin Q → Word) :=
  ∀ (b : Fin Q) (y : Fin M) (i : ℕ), (tr.idx b).plan (tr.cmd b) = .receive y i →
    (tr.idx b).state.hist.dag.past i ⊆ (tr.idx b).state.hist.inbox y →
    let a := (tr.base (b.val+1)).state.hist.event i
    ∃ q, Origin tr (b.val+1) i q ∧
      D1ReadWire.emitted p tr X key group tags b i = posted q ∧
      (∃ is : List ℕ, is.toFinset = Engine.inbox tr q a) ∧
      ∀ is : List ℕ, is.toFinset = Engine.inbox tr q a →
        ∃ v, Started p d x k w clock u tr X q a f group tags posted is v ∧
          Handed p tr q a y i b f group (tagAt tr tags q a) v

variable {p d x k w clock u tr X}
variable {f : Codec.Field key} {group : Word} {tags : Tags M} {posted : Fin Q → Word}

theorem every_pair (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X)
    (raw : key.raw = id) (ok : ∀ v : Seed S z, key.ok (W.pk z (generate S z v).1))
    (pos : 0 < key.width + bits z)
    (all : EverySend p d x k w clock u tr X f group tags posted) :
    EveryPair p d x k w clock u tr X f group tags posted := by
  intro b y i hit past act
  obtain ⟨j,born⟩ := D1Access.origin (tr:=tr) b.isLt (D1Traverse.arrival tr hit).seen
  let is := (Engine.inbox tr j act).toList
  have covers : is.toFinset = Engine.inbox tr j act := Finset.toList_toFinset _
  refine ⟨j,born,?_,⟨is,covers⟩,?_⟩
  · obtain ⟨v,h⟩ := start all born.pub covers
    obtain ⟨_,_,_,_,sent,_,same,_⟩ := h
    rw [D1ReadWire.emitted,born.born,Option.getD_some]
    exact (congrArg Work.value sent.frame.frame.work).symm.trans same
  intro seq ready
  obtain ⟨v,h⟩ := start all born.pub ready
  exact ⟨v,h,hand ordinary honest raw ok pos hit past born h.2.2.2.2.1⟩
end Charge

end BeeKEMVariants.Dynamic.Stream
end
