module

public import Proofs.BeeKEMVariants.D1.Machine.TransitVerified

@[expose] public section

noncomputable section
namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

open Feedback

namespace Program

def onFirst (a : Program) : Program where
  read x := a.read (left x)
  time := a.time.comp (left_time id')

def relay (g : Labels) : Program :=
  signed g (chain select (onFirst resend) (onFirst entire))

theorem relay_eq (g : Labels) (z : ℕ) (seed plan pub reply cache : Word)
    (visible : Bool) :
    let fresh := entry plan (packet visible pub reply) cache
    let body := pair plan (pair pub fresh)
    (relay g).read (state z seed fresh) =
      pair body (g.sign (z,seed,fresh.length,pair (g.group z) body)) := by
  dsimp only [relay]
  rw [signed_state]
  simp only [chain,onFirst,left_pair,select,resend,entire,state,entry,packet,right_pair]

end Program

variable {p : ℕ → ℕ} {B : ℕ → Type}

theorem relay_security (I : Inputs S W m q r)
    (h : Requirements.WordHKR (fun z ↦ (S.pairs z).length) bits I.program.pair I.program.share)
    (visible : Bool) (sendTag netTag : Labels)
    (hs : ComputableInPolyTime s encUnary encUnary)
    (ht : ComputableInPolyTime t encUnary encUnary)
    (V : Side.Family P bits m r B) (ok : Side.Uniform S W m q r V) :
    ∃ p, ComputableInPolyTime p encUnary encUnary ∧ Send.fits S W p ∧
      Realized I visible sendTag (Program.relay netTag) V s t p ∧
      Side.Secure I (Side.total s t)
        (network visible s m q p sendTag (Program.relay netTag)) V := by
  obtain ⟨p,time,fit,theory⟩ := verified I h
  exact ⟨p,time,fit,theory visible sendTag (Program.relay netTag) s t hs ht V ok⟩

end BeeKEMVariants.Dynamic.D1Transit
