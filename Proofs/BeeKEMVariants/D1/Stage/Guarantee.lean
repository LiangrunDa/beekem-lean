module

public import Proofs.BeeKEMVariants.D1.Stage.Window
public import Proofs.BeeKEMVariants.D1.Embedding.Uniform

@[expose] public section

namespace BeeKEMVariants.Dynamic.Stage
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open Heap Birth Roster
variable {Q M : ℕ} {q : Fin Q} {a : Variants.C1.Event (Fin M)} {g : Variants.C1.History (Fin M)}
    {r : Request (Fin M)} {creator : Fin M}

open Finset Replay Controller Vault BeeKEMVariants.Dynamic.Embedding
open IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open scoped BigOperators ENNReal

noncomputable section
variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} (S : Setup P bits) (z : ℕ)
    {A Ω : Type}
    (C : Ω → Client M (P z).PK (P z).SK (Bits (bits z)) A)
    (Q : ℕ) (anchor : Fin M)

def family (k : ℕ) (w : Ω) := actor (C w) k Q anchor

theorem eligible (k : ℕ) :
    Eligible S z (family z C Q anchor k) (slots Q M) where
  cover _ i := covers i
  score w j s I x :=
    let tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A :=
      ⟨C w,anchor,k,primitive S z,offset (slots Q M j) s,I,plain (draw S z x)⟩
    tr.safe j

theorem checks (k : ℕ) :
    Checks S z (family z C Q anchor k) (slots Q M) M := by
  intro j s v x b
  let tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A :=
    ⟨C v.1,anchor,k,primitive S z,offset (slots Q M j) s,v.2,plain (draw S z x)⟩
  exact tr.selected j b

theorem window_row (k : ℕ) (w : Ω) (t : ℕ) :
    rowMean S z (family z C Q anchor k w) t =
      rowMean S z (family z C Q anchor (min k (Q+1)) w) t := by
  unfold rowMean
  refine expect_congr rfl fun i _ ↦ expect_congr rfl fun x _ ↦ ?_
  let tr : Trace Q M (P z).PK (P z).SK (Bits (bits z)) A :=
    ⟨C w,anchor,k,primitive S z,t,i,plain (draw S z x)⟩
  exact tr.same_score

theorem clip [Fintype Ω] (k : ℕ) :
    delta S z (family z C Q anchor k) =
      delta S z (family z C Q anchor (min k (Q+1))) := by
  refine expect_congr rfl fun w _ ↦ ?_
  exact congrArg₂ (· - ·) (window_row S z C Q anchor k w _) (window_row S z C Q anchor k w _)

section Family
variable {A Ω : ℕ → Type} [∀ z, Fintype (Ω z)] {S : Setup P bits} {wire : PPT.Wire P}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]
    (player : ∀ z, Ω z → Client (D1Bounds.M m z) (P z).PK (P z).SK (Bits (bits z)) (A z))

def anchorAt (m : ℕ → ℕ) (z : ℕ) : Fin (D1Bounds.M m z) := ⟨0,Nat.succ_pos _⟩

def deploy (q : ℕ → ℕ) (z : ℕ) :=
  family z (player z) (D1Bounds.Q q z) (anchorAt m z)

def positions (q m : ℕ → ℕ) (z : ℕ) := slots (D1Bounds.Q q z) (D1Bounds.M m z)

theorem guarantee
    (p : PPT.Frontier.Inputs S wire m q r) (secure : PPT.Frontier.HKR S wire)
    (build : ∀ d, ∃ R : UniformChoice.Code,
        Implements S wire (deploy player q) (positions q m) d R) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (deploy player q z k)|) :=
  uniform_bound (D := deploy player q) (addr := positions q m) p secure
    (fun z k _ ↦ clip S z (player z) _ _ k)
    (fun z k _ _ ↦ eligible S z (player z) _ _ k)
    (fun z k _ _ ↦ checks S z (player z) _ _ k) build

end Family
end

end BeeKEMVariants.Dynamic.Stage
