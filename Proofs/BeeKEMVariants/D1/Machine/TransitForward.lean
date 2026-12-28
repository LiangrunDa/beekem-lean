module

public import Proofs.BeeKEMVariants.D1.Machine.TransitSecurity

@[expose] public section

namespace BeeKEMVariants.Dynamic.D1Transit

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Proofs.BeeKEM Proofs.BeeKEM.Security Proofs.BeeKEM.Variants.C1 IdealSecret ScalarTransfer
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open PPT PPT.Frontier PPT.Frontier.Fields
open TreeStack (size_pair size_unary)

variable {P : ℕ → Suite} {bits m q r s t : ℕ → ℕ} {S : Setup P bits} {W : Wire P}

open Feedback

namespace Program

def latest : Program := ⟨fun x ↦ left (right x),left_time (right_time id')⟩

def entire : Program := ⟨right,right_time id'⟩

def select : Program := ⟨fun x ↦ left (left (right x)),left_time latest.time⟩

def resend : Program :=
  ⟨fun x ↦ left (right (left (right x))),left_time (right_time latest.time)⟩

theorem latest_entry (z : ℕ) (seed plan body cache : Word) :
    latest.read (state z seed (entry plan body cache)) = pair plan body := by
  simp only [latest,state,entry,right_pair,left_pair]

theorem direct (z : ℕ) (seed plan pub reply cache : Word) (visible : Bool) :
    let x := state z seed (entry plan (packet visible pub reply) cache)
    select.read x = plan ∧ resend.read x = pub ∧
      entire.read x = entry plan (packet visible pub reply) cache := by
  simp only [select,resend,entire,state,entry,packet,right_pair,left_pair,and_self]

def chain (a b c : Program) : Program where
  read x :=
    let first := a.read x
    let second := b.read (pair x first)
    let third := c.read (pair x (pair first second))
    pair first (pair second third)
  time := by
    have b' := b.time.comp (pair_time id' a.time)
    have c' := c.time.comp (pair_time id' (pair_time a.time b'))
    exact pair_time a.time (pair_time b' c')

def signed (g : Labels) (a : Program) : Program where
  read x :=
    let z := Inspect.qTag (left x)
    let seed := right (left x)
    let body := a.read x
    pair body (g.sign (z,seed,(right x).length,pair (g.group z) body))
  time := by
    have x := ComputableInPolyTime.id' (encIn := encBits)
    have z := Inspect.qTag_time (left_time x)
    have msg := pair_time (g.group_time.comp z) a.time
    have req := z.prod ((right_time (left_time x)).prod ((length_bits.comp (right_time x)).prod msg))
    exact pair_time a.time (g.sign_time.comp req)

theorem signed_state (g : Labels) (a : Program) (z : ℕ) (seed cache : Word) :
    let body := a.read (state z seed cache)
    (signed g a).read (state z seed cache) =
      pair body (g.sign (z,seed,cache.length,pair (g.group z) body)) := by
  simp only [signed,state,Inspect.qTag,right_pair,left_pair,size_unary]

theorem increasing (plan body cache : Word) : cache.length < (entry plan body cache).length := by
  simp only [entry,size_pair]
  omega

def publicOnly (a : Program) : Program where
  read x := a.read (pair (left (left x)) (right x))
  time := a.time.comp (pair_time (left_time (left_time id')) (right_time id'))

theorem no_tape (a : Program) (z : ℕ) (seed cache : Word) :
    (publicOnly a).read (state z seed cache) = a.read (pair (encUnary z) cache) := by
  simp only [publicOnly,state,left_pair,right_pair]

end Program

end BeeKEMVariants.Dynamic.D1Transit
