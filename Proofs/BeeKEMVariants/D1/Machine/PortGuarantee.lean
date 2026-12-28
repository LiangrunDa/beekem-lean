module

public import Proofs.BeeKEMVariants.D1.Stage.Guarantee
public import Proofs.BeeKEMVariants.D1.Machine.PortMatch

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Port

open Cslib Turing.MultiTapeTM
open Proofs.BeeKEM Proofs.BeeKEM.Security
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open BeeKEMVariants.Dynamic.Embedding

variable {P : ℕ → Suite} {bits m q r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

theorem represents_deploy {A : ℕ → Type} {C : Family P bits m r A} (ok : Uniform S W m q r C) :
    ∃ a : Machine.Program, ∀ z k,
      delta S z (Stage.deploy (family S W m r a) q z k) = delta S z (Stage.deploy C q z k) := by
  obtain ⟨a,h⟩ := represents_delta ok
  exact ⟨a,fun z k ↦ h z k (Stage.anchorAt m z)⟩

theorem all_uniform_iff (hm : ComputableInPolyTime m encUnary encUnary) :
    (∀ (A : ℕ → Type) (C : Family P bits m r A), Uniform S W m q r C →
      UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (Stage.deploy C q z k)|)) ↔
    (∀ a : Machine.Program, UniformSmall (fun z k ↦
      ENNReal.ofReal |delta S z (Stage.deploy (family S W m r a) q z k)|)) := by
  constructor
  · exact fun h a ↦ h _ _ (family_uniform S W a hm)
  intro h A C ok
  obtain ⟨a,eq⟩ := represents_deploy ok
  exact (h a).mono fun z k _ ↦ le_of_eq (by rw [eq z k])

section Reduction

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem guarantee (p : Inputs S W m q r) (hk : HKR S W)
    (build : ∀ (a : Machine.Program) d, ∃ R : UniformChoice.Code,
      Implements S W (Stage.deploy (family S W m r a) q) (Stage.positions q m) d R)
    {A : ℕ → Type} {C : Family P bits m r A} (ok : Uniform S W m q r C) :
    UniformSmall (fun z k ↦ ENNReal.ofReal |delta S z (Stage.deploy C q z k)|) := by
  apply (all_uniform_iff (S := S) (W := W) (q := q) (r := r) p.size.members).mpr _ A C ok
  intro a
  exact Stage.guarantee (family S W m r a) p hk (build a)

end Reduction

end BeeKEMVariants.Dynamic.D1Port
