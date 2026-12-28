module

public import Proofs.BeeKEMVariants.D1.Simulation.FeedbackClock

@[expose] public section

namespace BeeKEMVariants.Dynamic.Feedback

open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open Cslib Turing.MultiTapeTM ComputableInPolyTime

variable {P : ℕ → Suite} {bits m t r : ℕ → ℕ} {S : Setup P bits} {W : Wire P}
    {z M Q : ℕ} {A : Type}

noncomputable section
open Requirements (WordHKR Source)

variable {p s : ℕ → ℕ} {B : ℕ → Type}

def feed (g : Labels) (m t p : ℕ → ℕ) := (Send.machine g m t p).feed

structure Verified (I : Inputs S W m t r) (g : Labels) (p : ℕ → ℕ) : Prop where
  width : ComputableInPolyTime p encUnary encUnary
  fits : Send.fits S W p
  fast : ∀ s, (feed g m t p).Fast s t
  uniform : ∀ {B : ℕ → Type} {V : Side.Family P bits m r B}, Side.Uniform S W m t r V →
    ∀ s, D1Port.Uniform S W m t (Side.total r s) (Side.composite S W (feed g m t p) s V)
  agreement : ∀ {B : ℕ → Type} (V : Side.Family P bits m r B) {s : ℕ → ℕ} (z k : ℕ)
    (w : ℕ → Bool) (u : Bits (r z)) (v : Bits (s z)) (clock : Side.Clock bits t z)
    (X : Side.Supply S t m z), ∃ J, Send.Match I g V k w u v clock X p J

theorem verified (I : Inputs S W m t r) (g : Labels)
    (hp : ComputableInPolyTime p encUnary encUnary) (width : Send.fits S W p) :
    Verified I g p := by
  have fast := Send.fast g I.size.members I.size.queries hp
  refine ⟨hp,width,fast,?_,?_⟩
  · exact fun ok s ↦ Side.uniform I.size.privateBits (fast s) ok
  · intro B V s z k w u v clock X
    exact Send.matched I g V k w u v clock X width

theorem exists_program (I : Inputs S W m t r) (g : Labels) : ∃ p, Verified I g p := by
  obtain ⟨p,time,width⟩ := Send.exists_width I
  exact ⟨p,verified I g time width⟩

def Secure (I : Inputs S W m t r) (g : Labels) (p : ℕ → ℕ) :=
  ∀ {s : ℕ → ℕ}, ComputableInPolyTime s encUnary encUnary →
    ∀ {B : ℕ → Type} {V : Side.Family P bits m r B}, Side.Uniform S W m t r V →
      Side.Secure I s (feed g m t p) V

theorem security (I : Inputs S W m t r) (g : Labels)
    (h : WordHKR (fun z ↦ (S.pairs z).length) bits I.program.pair I.program.share) :
    ∃ p, Verified I g p ∧ Secure I g p := by
  obtain ⟨p,ok⟩ := exists_program I g
  refine ⟨p,ok,?_⟩
  intro s hs B V hv
  exact Side.word_security I hs h (ok.fast s) hv

theorem source {L : ℕ → ℕ} (d : Source L bits) (hm : Source.Fast m)
    (ht : Source.Fast t) (hr : Source.Fast r) (g : Labels)
    (h : WordHKR L bits d.gen d.derive) :
    ∃ p, Verified (d.inputs hm ht hr) g p ∧ Secure (d.inputs hm ht hr) g p := by
  obtain ⟨p,ok⟩ := exists_program (d.inputs hm ht hr) g
  refine ⟨p,ok,?_⟩
  intro s hs B V hv
  exact Side.source_security hs d hm ht hr h (ok.fast s) hv

theorem machine {I : Inputs S W m t r} {g : Labels} (safe : Secure I g p)
    (hs : ComputableInPolyTime s encUnary encUnary) (a : Fields.Machine.Program) :
    Side.Secure I s (feed g m t p) (Side.machine S W m r a) :=
  safe hs (Side.machine_uniform S W a I.size.members)

end

end BeeKEMVariants.Dynamic.Feedback
