module

public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherSecure
public import Proofs.BeeKEM.Security.LiveAgreementWindowsCrossGatherToggle
public import Proofs.BeeKEM.Security.LiveWaveRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Agreement

namespace Observe.Windows.Cross.Projection.Gather

open IdealSecret SingleChallenge Wide Wide.Select Phase Phase.Private
open Phase.Learning
open Phase.Learning.HeldOut (Trace)
open Phase.Learning.BatchFit.Prune
open Phase.Learning.BatchFit.Prune.Filtered
open Wide.Select.Common.Pack
open Wide.Select.Meter (Actor)
open Phase.Private.Window

variable {P : Nat → Suite} {bits m q h r L : Nat → Nat} {σ : Nat → Type}
    (hh : ∀ z, 0 < h z) (S : Sampling.Setup P bits)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (X : Nat → Derived.Actors P bits m q)

namespace Adaptive.Full

variable (P : Nat → Suite) (n m r : Nat → Nat)

def directory : Directory m (fun _ ↦ 1) :=
  fun z _ ↦ ⟨0,Live.Wave.guests (m z),Live.Wave.nodup (m z)⟩

theorem positive (_ : Nat) : 0 < 1 := Nat.zero_lt_succ _

def limit (z : Nat) := capacity (m z) (r z+1)

theorem bound {m r : Nat → Nat} (pm : PolyBound m) (pr : PolyBound r) :
    PolyBound (limit m r) := poly pm (pr.add (PolyBound.const 1))

def standard (I : Nat → Type) :
    Entries P (fun z ↦ n z+1) m (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ Bool) I :=
  fun z _ _ ↦ ⟨⟨0,r z,parity (P z) (n z) (m z)⟩,4⟩

theorem paid (I : Nat → Type) :
    Paid (directory m) (limit m r) (fun _ ↦ 6) (standard P n m r I) := by
  intro z i y
  refine ⟨by change 4 ≤ 6; decide, fits _ _ _,?_⟩
  change capacity (Live.Wave.guests (m z)).length (r z+1) ≤ limit m r z+1
  rw [Live.Wave.size]
  exact Nat.le_succ _

def plain : Plain P (fun z ↦ n z+1) m (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ Bool) :=
  standard P n m r (fun _ ↦ Unit)

def supplied : TaggedChoices P (fun z ↦ n z+1) m (fun _ ↦ 1) (fun _ ↦ 0)
    (limit m r) (fun _ ↦ Bool) :=
  standard P n m r (fun z ↦ Wide.Slot (limit m r z) → (P z).PK)

def family (z : Nat) :=
  Adaptive.play (parity (P z) (n z) (m z)) 0 (Live.Wave.guests (m z)) (r z)

theorem emitted (z : Nat) :
    (emit (directory m z)
      ⟨⟨0,r z,parity (P z) (n z) (m z)⟩,4⟩).value.player (limit m r z+1) =
    family P n m r z := by
  simp only [emit, loaded]
  apply compile
  simp only [directory,Live.Wave.size]
  exact Nat.le_succ _

theorem plain_eq (j z : Nat) :
    rawPlayer (limit m r) (direct (directory m) (plain P n m r)) j z =
      family P n m r z := emitted P n m r z

theorem supplied_eq (j z : Nat) (tags : Wide.Slot (limit m r z) → (P z).PK) :
    flexPlayer (Adaptive.tagged (directory m) (supplied P n m r)) j z tags =
      family P n m r z := emitted P n m r z

theorem all_reached (z : Nat) {Ω : Type} (B : Data (User (m z)) Ω (P z) (n z+1))
    (f : Transform Ω (n z+1)) (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits (n z+1))) :
    let b := selected B f k w ω 0 (Live.Wave.guests (m z))
    let t := (B.derived f).game.run (family P n m r z) k w ω
    History 0 (Live.Wave.guests (m z)) (rounds (r z) b) (Public.visible t) ∧
      challengeCount t.log = m z+1 ∧ t.guess = b ∧
      (Game.Accept k true t ↔ 0 < k ∧ k ≤ r z+1 ∧ b = true) := by
  have hist := reached (parity (P z) (n z) (m z)) B f k w ω 0 (Live.Wave.guests (m z))
    (r z) (Live.Wave.nodup _)
  rw [turn_eq] at hist
  refine ⟨hist,?_,?_,accept _ _ _ _ _ _ _ _ (Live.Wave.nodup _)⟩
  · exact hist.count.trans (congrArg Nat.succ (Live.Wave.size (m z)))
  exact (voted _ _ _ _ _ _ _ _ _).trans (vote_eq _ _ _ _ _ _ _ _)

end Adaptive.Full

end Observe.Windows.Cross.Projection.Gather

end Proofs.BeeKEM.Security.Live.Agreement
