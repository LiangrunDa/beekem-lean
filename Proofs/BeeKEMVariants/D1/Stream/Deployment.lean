module

public import Proofs.BeeKEMVariants.D1.Stream.Coupled

@[expose] public section

noncomputable section

namespace BeeKEMVariants.Dynamic.Stream
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1
open IdealSecret PPT PPT.Frontier PPT.Frontier.Fields
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Heap Birth Replay Controller Stage

variable {Q M z : ℕ} {P : ℕ → Suite} {bits m t r : ℕ → ℕ}
  {S : Setup P bits} {W : Wire P} {A : Type}

namespace Augmented

open Cslib Turing.MultiTapeTM ComputableInPolyTime ScalarTransfer
open D1Wire Feedback D1Transit
variable {s l cap : ℕ → ℕ}

def Deployment (p : Inputs S W m t r) : Prop :=
  ∃ cap : ℕ → ℕ, ComputableInPolyTime cap encUnary encUnary ∧ Send.fits S W cap ∧
    ∀ (g : Labels) (link : D1Transit.Program) (s l : ℕ → ℕ),
    ComputableInPolyTime s encUnary encUnary → ComputableInPolyTime l encUnary encUnary →
    ∀ {B : ℕ → Type} (V : Side.Family P bits m r B), Side.Uniform S W m t r V →
    let f := Routing.network s m t cap g link
    let len := Side.total s l
    f.Fast len t ∧ D1Port.Uniform S W m t (Side.total r len) (Side.composite S W f len V) ∧
    Side.Secure p len f V ∧ ∃ a, Evidence p f len a V ∧ coupled p cap g link s l a V

variable (p : Inputs S W m t r)

theorem combine
    (safe : ∀ {j : ℕ → ℕ}, ComputableInPolyTime j encUnary encUnary →
      ∀ {f : Side.Feed}, f.Fast j t → ∀ {B : ℕ → Type} (V : Side.Family P bits m r B),
      Side.Uniform S W m t r V → Side.Secure p j f V) :
    Deployment p := by
  obtain ⟨cap,hp,fits⟩ := Send.exists_width p
  refine ⟨cap,hp,fits,?_⟩
  intro g link s l hs hl B V ok f len
  have fast := Routing.network_fast g link p.size.members p.size.queries hp hs l
  have good := safe (unary_add' hs hl) fast V ok
  obtain ⟨a,e⟩ := evidence p f len V ok good
  exact ⟨fast,Side.uniform p.size.privateBits fast ok,good,a,e,
    couple p cap g link s l a V fits e.same⟩

theorem from_words
    (secure : Requirements.WordHKR (fun z ↦ (S.pairs z).length) bits
      p.program.pair p.program.share) : Deployment p :=
  combine p (fun {_} hs {_} fast {_} _ ok ↦ Side.word_security p hs secure fast ok)

theorem from_source {L : ℕ → ℕ} (d : Requirements.Source L bits)
    (hm : Requirements.Source.Fast m) (ht : Requirements.Source.Fast t)
    (hr : Requirements.Source.Fast r)
    (secure : Requirements.WordHKR L bits d.gen d.derive) :
    Deployment (d.inputs hm ht hr) :=
  combine _ (fun {_} hs {_} fast {_} _ ok ↦ Side.source_security hs d hm ht hr secure fast ok)

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    [∀ z, Countable (P z).PK]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK]

theorem from_hkr (h : HKR S W) : Deployment p :=
  combine p (fun {_} hs {_} fast {_} _ ok ↦ Side.security p hs h fast ok)

end Augmented

end BeeKEMVariants.Dynamic.Stream
end
