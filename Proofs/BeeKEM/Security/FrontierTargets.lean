module

public import Proofs.BeeKEM.Security.FrontierColdClass
public import Proofs.BeeKEM.Security.FrontierSwitch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal
open Phase.Private Phase.Private.Single
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Wide.Select.Meter (Actor)
open Residual (Amount magnitude)
open Oracle
open Oracle.RandomBits (clipped clipped_le clipped_pos)
open Levels.Online
open Phase.Private.Window
open Attention (mass)
open Transfer.Supported.UniformTests.Certificates.Local
open Transfer.Supported.Typical.Balance

namespace FrontierBound

variable {P : Nat → Suite} {bits m q h : Nat → Nat}
    {d : Nat} {u : Many.Test m q}

open Transfer.Output

def bright (u : Many.Test m q) : Many.Test m q :=
  fun z k i t ↦ u z k i t ∧ ¬ TracePlan.Unseen i t

def remaining (m q : Nat → Nat) (d : Nat) : Many.Test m q :=
  fun z k i t ↦ bright (CountTests.residual m q (budget q d)) z k i t ∧
    Frontier.difficult (Varying.positive q z) d k i t

theorem remaining_of (d₀ : 3 ≤ d) :
    Sub (bright (CountTests.residual m q (budget q d))) (remaining m q d) := by
  refine ⟨0,?_⟩
  intro z k _ pos _ i t run hit yes
  refine ⟨yes,?_⟩
  obtain ⟨⟨_,bad⟩|⟨_,full,_,high⟩,clear⟩ := yes
  · exact Frontier.denied_nine run hit pos bad clear
  exact Frontier.expensive_nine run hit d₀ full high

theorem remaining_never (d : Nat) (few : ∃ N, ∀ z, N ≤ z → q z ≤ 8) :
    Sub (remaining m q d) (never m q) := by
  obtain ⟨N,low⟩ := few
  exact ⟨N,fun {_ _} ge _ _ {_ _} _ _ yes ↦ Nat.not_succ_le_self 8 (yes.2.1.trans (low _ ge))⟩

namespace Split

variable (u : Many.Test m q) (pq : PolyBound q)

def cells : Transfer.Classes u where
  groups := Family.Folded.RosterCases.groups m pq
  part j z k i t := u z k i t ∧ (RosterTest.classify k i t).value = j z
  sound _ _ _ _ _ _ _ _ _ yes eq := ⟨yes,eq⟩

variable (j : Pinned.Choice (cells u pq).groups)

def first (a : Nat → Fin 4) (z : Nat) : Bool := decide (a z = (0 : Fin 4))

theorem left :
    Sub (active ((cells u pq).part j) (fun z ↦ first j z = true)) (unseen m q) := by
  refine ⟨0,?_⟩
  rintro z k _ pos _ i t run hit ⟨⟨_,eq⟩,yes⟩
  simp only [first,decide_eq_true_eq] at yes
  exact (RosterTest.first_iff run hit pos).mp (eq.trans yes)

theorem right :
    Sub (active ((cells u pq).part j) (fun z ↦ first j z = false)) (bright u) := by
  refine ⟨0,?_⟩
  rintro z k _ pos _ i t run hit ⟨⟨ok,eq⟩,no⟩
  simp only [first,decide_eq_false_iff_not] at no
  exact ⟨ok,fun bad ↦ no (eq.symm.trans ((RosterTest.first_iff run hit pos).mpr bad))⟩

end Split

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

variable {hh : ∀ z, 0 < h z} {S : Setup P bits} {reveal : Bool}
    (pm : PolyBound m) (pq : PolyBound q)
    (room : ∀ z, Nat.clog 2 (q z+2) ≤ h z) (ok : S.Fast)

open ByRequest.Static

variable (ph : PolyBound h) (small : Negligible S.honestError)

section

include pm pq in
theorem flex_join (one : ∀ b : ∀ z, User (m z), Transfer.FlexTarget hh S (blind q b))
    (two : Transfer.FlexTarget hh S (bright u)) : Transfer.FlexTarget hh S u := by
  apply (Split.cells u pq).flex pq
  intro j
  exact flex_switch pq (Split.first j) (Split.left u pq j) (Split.right u pq j)
    (flex_blind pm pq one) two

variable (sec : WithRegistration S q reveal (ByRequest.Static.flex pm pq S))
include pm pq room ok ph small sec

theorem flex_targets (d₀ : 3 ≤ d) :
    FlexAll hh S m q ↔ (∀ b : ∀ z, User (m z), Transfer.FlexTarget hh S (blind q b)) ∧
      Transfer.FlexTarget hh S (remaining m q d) := by
  constructor
  · intro all
    have pass := (Target.flex_all pm ok.bits pq ph room small).mp all
    exact ⟨fun _ ↦ Transfer.flex_necessary pass,Transfer.flex_necessary pass⟩
  rintro ⟨one,two⟩
  apply (ByRequest.Static.flex_target pm pq room ok ph small sec (poly pq d)).mpr
  exact flex_join pm pq one ((remaining_of d₀).flex pq two)

theorem flex_nine_all (few : ∃ N, ∀ z, N ≤ z → q z ≤ 8) :
    FlexAll hh S m q ↔ ∀ b : ∀ z, User (m z), Transfer.FlexTarget hh S (blind q b) := by
  rw [flex_targets pm pq room ok ph small sec (le_refl 3)]
  exact and_iff_left ((remaining_never 3 few).flex pq Transfer.Output.flex_never)

end

section

include pm pq in
theorem raw_join (one : ∀ b : ∀ z, User (m z), Transfer.RawTarget hh S (blind q b))
    (two : Transfer.RawTarget hh S (bright u)) : Transfer.RawTarget hh S u := by
  apply (Split.cells u pq).raw pq
  intro j
  exact raw_switch pq (Split.first j) (Split.left u pq j) (Split.right u pq j)
    (raw_blind pm pq one) two

variable (sec : WithRegistration S q reveal (ByRequest.Static.raw pm pq S))
    (out : ∀ J : ByRequest.Static.RawRun P bits pm pq,
      RandomBits.Unary.Root S.S S.T q S.e (ByRequest.Static.root pm pq S J))
include pm pq room ok ph small sec out

theorem raw_targets (d₀ : 3 ≤ d) :
    RawAll hh S m q ↔ (∀ b : ∀ z, User (m z), Transfer.RawTarget hh S (blind q b)) ∧
      Transfer.RawTarget hh S (remaining m q d) := by
  constructor
  · intro all
    have pass := (Target.raw_all pm ok.bits pq ph room small).mp all
    exact ⟨fun _ ↦ Transfer.raw_necessary pass,Transfer.raw_necessary pass⟩
  rintro ⟨one,two⟩
  apply (ByRequest.Static.raw_target pm pq room ok ph small sec out (poly pq d)).mpr
  exact raw_join pm pq one ((remaining_of d₀).raw pq two)

theorem raw_nine_all (few : ∃ N, ∀ z, N ≤ z → q z ≤ 8) :
    RawAll hh S m q ↔ ∀ b : ∀ z, User (m z), Transfer.RawTarget hh S (blind q b) := by
  rw [raw_targets pm pq room ok ph small sec out (le_refl 3)]
  exact and_iff_left ((remaining_never 3 few).raw pq Transfer.Output.raw_never)

end

end FrontierBound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
