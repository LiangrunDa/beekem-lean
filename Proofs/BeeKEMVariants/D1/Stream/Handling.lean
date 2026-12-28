module

public import Proofs.BeeKEMVariants.D1.Stream.EveryPair
public import Proofs.BeeKEMVariants.D1.Stream.Exact
public import Proofs.BeeKEMVariants.D1.Protocol.ChainMaterialFinal
public import Proofs.BeeKEMVariants.D1.Tables.Space
public import Proofs.BeeKEMVariants.D1.Paths.ReadWireLive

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

variable (p : Inputs S W m t r) (d : Client M Word Word Word A) (x : Fin M)
    (k : ℕ) (w : ℕ → Bool) (clock : Fin Q → Bits (bits z)) (u : Fin Q → ℕ → Bool)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    (X : Embedding.Draws S z (Q*(M+1)))
    {key : Code Word} (f : Codec.Field key)
    (group : Word) (tags aux : Tags M) (posted : Fin Q → Word)

structure Handling : Prop where
  send : EverySend p d x k w clock u tr X f group tags posted
  opened : EveryPair p d x k w clock u tr X f group tags posted
  cold : ∀ q a, tr.Posted q a → ∃ is : List ℕ, is.toFinset = Engine.inbox tr q a ∧
    ∃ v, Started p d x k w clock u tr X q a f group tags posted is v
  processed : D1ReadWire.Delivery p tr X f
  indexed : ∀ n ≤ Q, ∀ B, 0 < B → ChainMaterial.Local.Prefix p tr X key B n group tags
  update : ∀ n ≤ Q, ∀ q : Fin Q, q.val < n → ∀ a, tr.Posted q a → ∀ y, a.row = some y →
    UpdateBill tr n q a y key group tags aux
  counted : ∀ n ≤ Q,
    total p d x k w clock u key n group tags aux = accumulate tr n (due tr n key group tags aux)
  memory : ∀ (n : ℕ) (le : n ≤ Q), ∀ y, Space.coreAt tr le k y ≤ Space.need tr n k y ∧
    D1Access.Space (Space.indexAt tr n k y) k (D1Ring.personal tr n y).card
  privateSlots : ∀ n ≤ Q, (∑ y, Space.activeSlots tr n k y) ≤ n

variable {p d x k w clock u tr X f}
    {c : Client M (P z).PK (P z).SK (Bits (bits z)) A}
    {I : Addr Q M → Bits (bits z)} {cap : ℕ}

theorem handling (sim : Simulates S W z c d) (ph : Physical p x c d k w clock u X I cap)
    (ok : ∀ v : Seed S z, (W.pk z (generate S z v).1).length ≤ cap)
    (records : ∀ i : Fin Q, ∀ e, (Play.actual z x c X k (Play.threshold Q M false) I).Posted i e →
      (primary p d x k w clock u (padded id cap) group tags i).map Work.value = some (posted i)) :
    Handling p d x k w clock u (Play.actual z x c X k (Play.threshold Q M false) I) X
      (Codec.paddedField cap) group tags aux posted := by
  let tr := Play.actual z x c X k (Play.threshold Q M false) I
  have pos : 0 < (padded id cap).width + bits z := by change 0 < cap+1+bits z; omega
  have hs := every_send (Codec.paddedField cap) ph.toWitness sim ok pos group tags posted records
  refine ⟨hs,every_pair rfl rfl rfl ok pos hs,?_,D1ReadWire.delivery p tr _ rfl rfl rfl ok pos,
    ?_,?_,fun _ le ↦ ph.toAccount.exact sim group tags aux le,?_,?_⟩
  · intro q a pub
    let is := (Engine.inbox tr q a).toList
    have eq : is.toFinset = Engine.inbox tr q a := Finset.toList_toFinset _
    exact ⟨is,eq,start hs pub eq⟩
  · intro n le B wide
    exact ChainMaterial.Local.prefix_at p tr (ph.localViews.material B wide n le group tags aux).base wide
  · intro n le q prior a pub y live
    exact update_bill tr group tags aux le prior pub live
  · intro n le y
    exact ⟨Space.direct_site tr le k y,Space.direct_index tr le k y⟩
  · intro n le
    exact (Space.rings tr le k).1.trans (Space.rings tr le k).2
end Charge

end BeeKEMVariants.Dynamic.Stream
end
