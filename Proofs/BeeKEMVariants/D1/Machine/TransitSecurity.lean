module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackClock
public import Proofs.BeeKEMVariants.D1.Machine.TransitCache

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

open Feedback

variable {p : ℕ → ℕ} {B : ℕ → Type} {V : Side.Family P bits m r B}

def network (visible : Bool) (s m q p : ℕ → ℕ) (g : Labels) (a : Program) :=
  cascade visible s (Send.machine g m q p).feed (archive m a)

theorem network_fast (visible : Bool) (g : Labels) (a : Program)
    (hm : ComputableInPolyTime m encUnary encUnary)
    (hq : ComputableInPolyTime q encUnary encUnary)
    (hp : ComputableInPolyTime p encUnary encUnary)
    (hs : ComputableInPolyTime s encUnary encUnary) (t : ℕ → ℕ) :
    (network visible s m q p g a).Fast (Side.total s t) q :=
  cascade_fast visible hs (Send.fast g hm hq hp _) (archive_fast hm hq a t)

theorem secure (visible : Bool) (g : Labels) (a : Program) (I : Inputs S W m q r)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (h : Requirements.WordHKR (fun z ↦ (S.pairs z).length) bits I.program.pair I.program.share)
    (hp : ComputableInPolyTime p encUnary encUnary) (ok : Side.Uniform S W m q r V) :
    Side.Secure I (Side.total s t) (network visible s m q p g a) V :=
  Side.word_security I (unary_add' hs ht) h
    (network_fast visible g a I.size.members I.size.queries hp hs t) ok

theorem deployed (I : Inputs S W m q r)
    (h : Requirements.WordHKR (fun z ↦ (S.pairs z).length) bits I.program.pair I.program.share) :
    ∃ p, ComputableInPolyTime p encUnary encUnary ∧ Send.fits S W p ∧
      ∀ (visible : Bool) (g : Labels) (a : Program) (s t : ℕ → ℕ),
      ComputableInPolyTime s encUnary encUnary → ComputableInPolyTime t encUnary encUnary →
      ∀ {B : ℕ → Type} (V : Side.Family P bits m r B), Side.Uniform S W m q r V →
        Side.Secure I s (Send.machine g m q p).feed V ∧
        Side.Secure I (Side.total s t) (network visible s m q p g a) V := by
  obtain ⟨cap,time,ok⟩ := Send.exists_width I
  refine ⟨cap,time,ok,?_⟩
  intro visible g a s t hs ht B V hv
  exact ⟨Send.secure g I hs h time hv,secure visible g a I hs ht h time hv⟩

theorem machine (visible : Bool) (g : Labels) (a : Program) (I : Inputs S W m q r)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (h : Requirements.WordHKR (fun z ↦ (S.pairs z).length) bits I.program.pair I.program.share)
    (hp : ComputableInPolyTime p encUnary encUnary) (v : Machine.Program) :
    Side.Secure I (Side.total s t) (network visible s m q p g a) (Side.machine S W m r v) :=
  secure visible g a I hs ht h hp (Side.machine_uniform S W v I.size.members)

end BeeKEMVariants.Dynamic.D1Transit
