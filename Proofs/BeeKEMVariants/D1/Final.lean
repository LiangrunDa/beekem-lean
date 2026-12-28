module

public import Proofs.BeeKEMVariants.D1.Stream.Routed

@[expose] public section

noncomputable section
namespace BeeKEMVariants.D1
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open BeeKEMVariants.Dynamic Stream Stream.Augmented
open Cslib Turing.MultiTapeTM
open Feedback D1Transit

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P}

def Conclusion (p : Inputs S W m t r) : Prop :=
  ∃ cap : ℕ → ℕ, PriceWidth.Budget S W m t cap ∧
    (∀ {B : ℕ → Type} (C : D1Port.Family P bits m r B), D1Port.Uniform S W m t r C →
      ∃ a, Standard p C cap a) ∧
    ∀ (g : Labels) (link : D1Transit.Program) (s l : ℕ → ℕ),
    ComputableInPolyTime s encUnary encUnary → ComputableInPolyTime l encUnary encUnary →
    ∀ {B : ℕ → Type} (V : Side.Family P bits m r B), Side.Uniform S W m t r V →
    let f := Routing.network s m t cap g link
    let len := Side.total s l
    f.Fast len t ∧ D1Port.Uniform S W m t (Side.total r len) (Side.composite S W f len V) ∧
    Side.Secure p len f V ∧ ∃ a, Evidence p f len a V ∧ Routed p cap g link s l a V

theorem assemble (p : Inputs S W m t r)
    (plain : ∀ {B : ℕ → Type} (C : D1Port.Family P bits m r B),
      D1Port.Uniform S W m t r C → Requirements.Conforms p C)
    (side : Deployment p) : Conclusion p := by
  obtain ⟨cap,time,fit,all⟩ := side
  refine ⟨cap,PriceWidth.of_cap p time fit,?_,?_⟩
  · intro B C legal
    exact standard p C cap fit (plain C legal) legal
  intro g link s l hs hl B V legal
  obtain ⟨fast,uniform,safe,a,law,path⟩ := all g link s l hs hl V legal
  exact ⟨fast,uniform,safe,a,law,routed p cap g link s l a V fit path⟩

theorem verified_words (p : Inputs S W m t r)
    (h : Requirements.WordHKR (fun z ↦ (S.pairs z).length) bits
      p.program.pair p.program.share) : Conclusion p :=
  assemble p (fun {_} _ legal ↦ Requirements.word_game p h legal) (from_words p h)

theorem verified_source {L : ℕ → ℕ} (d : Requirements.Source L bits)
    (hm : Requirements.Source.Fast m) (ht : Requirements.Source.Fast t)
    (hr : Requirements.Source.Fast r)
    (h : Requirements.WordHKR L bits d.gen d.derive) :
    Conclusion (d.inputs hm ht hr) :=
  verified_words (d.inputs hm ht hr) h

open Requirements.Instantiation

theorem verified_ranked {order n seed : ℕ → ℕ} [∀ z, NeZero (order z)]
    (d : Ranked order n seed) (e : Stretch seed n)
    (hm : Requirements.Source.Fast m) (ht : Requirements.Source.Fast t)
    (hr : Requirements.Source.Fast r) (ddh : d.DDH) (prg : PRG e) :
    Conclusion ((d.source e).inputs hm ht hr) :=
  verified_source (d.source e) hm ht hr (d.hkr e ddh prg)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem verified (p : Inputs S W m t r) (h : HKR S W) : Conclusion p :=
  assemble p (fun {_} C legal ↦ D1.security p C h legal) (from_hkr p h)

end BeeKEMVariants.D1
end
