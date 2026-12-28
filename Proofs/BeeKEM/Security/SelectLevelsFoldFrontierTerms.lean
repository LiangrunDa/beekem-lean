module

public import Proofs.BeeKEM.Security.SelectLevelsFoldFrontierPrice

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

variable {P : Nat → Suite} {bits m q h r : Nat → Nat} {σ : Nat → Type}
    {T : Tagged P bits m q σ r} {A : Phase.Private.Original P bits m σ r}
    {z k d : Nat}

def budget (q : Nat → Nat) (d : Nat) := fun z ↦ (q z+1)^d

theorem poly (pq : PolyBound q) (d : Nat) : PolyBound (budget q d) := by
  unfold budget
  induction d with
  | zero => simp only [pow_zero]; exact PolyBound.const 1
  | succ d ih => simp only [pow_succ]; exact ih.mul (pq.add (PolyBound.const 1))

def cold (m q : Nat → Nat) : PublicEvent m :=
  Many.someSlot (q := q) (fun _ _ i t ↦ TracePlan.Unseen i t)

def tail (m q : Nat → Nat) (d : Nat) : PublicEvent m := fun z k t ↦
  Many.someSlot (CountTests.residual m q (budget q d)) z k t ∧ ¬ cold m q z k t

def exceptional (m q : Nat → Nat) (d : Nat) : PublicEvent m := fun z k t ↦
  ¬ cold m q z k t ∧ ∃ i : Slot (q z), Screen.Accept k i.val t ∧ Frontier.extra d i t

variable {t : Transcript (User (m z))}

theorem unavoidable (pos : 1 ≤ k)
    (run : Replay.RealLog (q z) (Varying.positive q z) k t)
    (yes : cold m q z k t) {c : Nat} (D : Choice.Plan (m z) (q z) c) :
    D.rest (Varying.positive q z) k t := by
  obtain ⟨i,hit,bad⟩ := yes
  obtain ⟨r,mark⟩ := Coverage.at_request run hit.2
  refine ⟨i,hit,r,mark,Native.present_of_hit run hit,?_⟩
  rintro ⟨a,served⟩
  exact Frontier.no_roster_cover run hit bad pos ⟨_,served⟩

theorem split (m q : Nat → Nat) (d : Nat) :
    RealIff q (Many.someSlot (CountTests.residual m q (budget q d)))
      (fun z k t ↦ cold m q z k t ∨ tail m q d z k t) := by
  intro z k pos _ t run
  constructor
  · intro yes
    exact or_iff_not_imp_left.mpr fun no ↦ ⟨yes,no⟩
  rintro (⟨i,hit,dark⟩|⟨yes,_⟩)
  · exact ⟨i,hit,.inl ⟨Native.present_of_hit run hit,Frontier.cold_denied run hit pos dark⟩⟩
  exact yes

theorem tail_sub (m q : Nat → Nat) (d₀ : 3 ≤ d) :
    RealSub q (tail m q d) (exceptional m q d) := by
  rintro z k pos _ t run ⟨⟨i,hit,bad⟩,no⟩
  refine ⟨no,i,hit,?_⟩
  rcases bad with ⟨_,bad⟩|⟨_,full,_,high⟩
  · exact Frontier.denied run hit pos bad fun dark ↦ no ⟨i,hit,dark⟩
  exact Frontier.expensive run hit d₀ full high

theorem short (few : q z ≤ 6) : ¬ exceptional m q d z k t :=
  by
    rintro ⟨_,_,_,_,_,cost,_⟩
    omega

theorem two (few : (Frontier.edits t).card ≤ 2) : ¬ exceptional m q d z k t :=
  by
    rintro ⟨_,_,_,many,_⟩
    exact Nat.not_succ_le_self 2 (many.trans few)

end FrontierBound

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.Family.Disclosure.Reads
