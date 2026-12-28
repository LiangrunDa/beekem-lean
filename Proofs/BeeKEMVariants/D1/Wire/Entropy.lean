module

public import Proofs.BeeKEMVariants.D1.Wire.EntropyBits

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Wire.Entropy

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT ScalarTransfer.KeyLaw UniformEntry Stage Finset
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Cslib Turing.MultiTapeTM
open scoped BigOperators

variable {Q M n b z : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)}
    {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {A : Type}

def blocks (S : Setup P bits) (z Q M : ℕ) :
    Embedding.Draws S z (Q*(M+1)) ≃ (Fin Q → Block M (S.pairs z).length (bits z)) :=
  (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl (Embedding.Raw S z))).trans
    (Equiv.curry (Fin Q) (Fin (M+1)) (Embedding.Raw S z))

theorem blocks_apply (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) :
    blocks S z Q M X q = block (M := M) X q := rfl

set_option synthInstance.maxSize 1024 in
theorem blocks_mean (S : Setup P bits) (z Q M : ℕ)
    (f : (Fin Q → Block M (S.pairs z).length (bits z)) → ℝ) :
    (𝔼 X : Embedding.Draws S z (Q*(M+1)), f (fun q : Fin Q ↦ block (M := M) X q)) =
      𝔼 y : Fin Q → Block M (S.pairs z).length (bits z), f y :=
  Fintype.expect_equiv (blocks S z Q M) _ _ (fun _ ↦ rfl)

def bitsOf (h : Variants.C1.History (Fin M)) (a : Variants.C1.Event (Fin M))
    (x : Block M n b) : Bits (width (dirty h a) a.row.isSome n b) :=
  flatten (dirty h a) a.row.isSome n b (project (dirty h a) a.row.isSome x)

theorem bitsOf_mean (h : Variants.C1.History (Fin M)) (a : Variants.C1.Event (Fin M))
    (shape : ∀ i ∈ dirty h a, 0 < i ∧ i < M) (n b : ℕ)
    (f : Bits (width (dirty h a) a.row.isSome n b) → ℝ) :
    (𝔼 x : Block M n b, f (bitsOf h a x)) = 𝔼 t, f t :=
  (project_mean _ _ shape (fun s ↦ f (flatten (dirty h a) a.row.isSome n b s))).trans
    (Fintype.expect_equiv (flatten (dirty h a) a.row.isSome n b) _ _ fun _ ↦ rfl)

def emit (k : Code Word) (headBits auth : Word) (w : Work (Result b)) :=
  emitWire k b headBits auth (wire w)

variable (p : Frontier.Inputs S W m t r)
    (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
    {X : Embedding.Draws S z (Q*(M+1))}

def fromBlock (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q)
    (a : Variants.C1.Event (Fin M)) : Work (Result (bits z)) :=
  let h := (tr.idx q).state.hist
  let old := oldPackets (W.pk z) List.ofFn tr q a.author
  sample p.program z h old a (S.pairs z).length (bits z) (bitsOf h a (block X q))

theorem fromBlock_real (ordinary : tr.π = Embedding.primitive S z)
    (honest : tr.lane = Recover.lane S z X) (pub : tr.Posted q a) :
    fromBlock p tr X q a = actual tr S W q a := by
  dsimp only [fromBlock,bitsOf]
  rw [sample_project]
  exact real_full p tr ordinary honest pub

theorem emit_eq (X : Embedding.Draws S z (Q*(M+1))) (q : Fin Q) (a : Variants.C1.Event (Fin M))
    (k : Code Word) (headBits auth : Word) :
    emit k headBits auth (fromBlock p tr X q a) = outgoing p tr X q a k headBits auth := by
  dsimp only [fromBlock,bitsOf]
  rw [sample_project]
  rfl

theorem uniform (p : Frontier.Inputs S W m t r) :
    ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧
      ∀ {Q M z : ℕ} {A : Type} (tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A)
        {X : Embedding.Draws S z (Q*(M+1))} {q : Fin Q} {a : Variants.C1.Event (Fin M)},
        tr.π = Embedding.primitive S z → tr.lane = Recover.lane S z X → tr.Posted q a →
        let k := padded id (cap z)
        let out := fromBlock p tr X q a
        out = actual tr S W q a ∧
        out.cost.randomBits (S.pairs z).length (bits z) =
          width (dirty (tr.idx q).state.hist a) a.row.isSome (S.pairs z).length (bits z) ∧
        ∀ headBits auth, Transmission (S := S) tr W q a k headBits auth
          (emit k headBits auth out) := by
  obtain ⟨cap,time,all⟩ := D1Wire.uniform p
  refine ⟨cap,time,?_⟩
  intro Q M z A tr X q a ordinary honest pub
  refine ⟨fromBlock_real p tr ordinary honest pub,?_,?_⟩
  · dsimp only [fromBlock]
    rw [sample_cost]
  intro headBits auth
  rw [emit_eq]
  exact all tr ordinary honest pub headBits auth

end BeeKEMVariants.Dynamic.D1Wire.Entropy
