module

public import Proofs.BeeKEMVariants.D1.Machine.TransitRoutingMatch

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

namespace Routing

open Feedback Finset
open scoped BigOperators

variable {p : ℕ → ℕ} {B : ℕ → Type} {z : ℕ}
    (I : Inputs S W m q r) (g : Labels) (a : Program)
    (V : Side.Family P bits m r B)

def Realized (s t p : ℕ → ℕ) : Prop :=
  ∀ (z k : ℕ) (w : ℕ → Bool) (u : Bits (r z)) (seed : Bits (Side.total s t z))
    (clock : Side.Clock bits q z) (X : Side.Supply S q m z),
    ∃ (x : Bits (s z)) (y : Bits (t z)) (J : Birth.Addr (q z+1) (m z+1) → Bits (bits z)),
      seed = join x y ∧ Match I g a V k w u x y clock X p J

theorem realized (ok : Send.fits S W p) (s t : ℕ → ℕ) :
    Realized I g a V s t p := by
  intro z k w u seed clock X
  obtain ⟨⟨x,y⟩,rfl⟩ := (Product.cut (s z) (t z)).symm.surjective seed
  obtain ⟨J,h⟩ := matched I g a V k w u x y clock X ok
  exact ⟨x,y,J,rfl,h⟩

section Abstract

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem for_width (h : HKR S W) (hp : ComputableInPolyTime p encUnary encUnary)
    (fit : Send.fits S W p) (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary) (ok : Side.Uniform S W m q r V) :
    Realized I g a V s t p ∧ Side.Secure I (Side.total s t) (network s m q p g a) V :=
  ⟨realized I g a V fit s t, Side.security I (unary_add' hs ht) h
    (network_fast g a I.size.members I.size.queries hp hs t) ok⟩

theorem verified_hkr (h : HKR S W) :
    ∃ p, ComputableInPolyTime p encUnary encUnary ∧ Send.fits S W p ∧
      ∀ (g : Labels) (a : Program) (s t : ℕ → ℕ),
      ComputableInPolyTime s encUnary encUnary → ComputableInPolyTime t encUnary encUnary →
      ∀ {B : ℕ → Type} (V : Side.Family P bits m r B), Side.Uniform S W m q r V →
        Realized I g a V s t p ∧
        Side.Secure I (Side.total s t) (network s m q p g a) V := by
  obtain ⟨cap,time,fit⟩ := Send.exists_width I
  refine ⟨cap,time,fit,?_⟩
  intro tag prog s t hs ht B U ok
  exact for_width I tag prog U h time fit hs ht ok

end Abstract

end Routing
end BeeKEMVariants.Dynamic.D1Transit
