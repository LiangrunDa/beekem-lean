module

public import Proofs.BeeKEM.PPT.Frontier.RankCompare
public import Proofs.BeeKEM.PPT.Frontier.RankDensity

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Live.Wide.Select.Levels
open Levels.Online
open Phase.Learning.BatchFit.Prune.Sampling (Setup)
open IdealSecret (Bits)
open Lottery.AddressSampler (rank)

namespace Ranking

variable {M Q h k n : Nat} {A : Type} {enc : A ↪ Word}

open Phase.Private Phase.Private.Window
variable {P : Nat → Suite} {bits m q r N d : Nat → Nat} {S : Setup P bits} {W : Wire P}

abbrev Rule (m q : Nat → Nat) :=
  ∀ z, Nat → Wide.Slot (q z) → Transcript (User (m z)) → Prop

variable {R : Rule m q}

structure Selects (d : Nat → Nat) (R : Rule m q) where
  code : Moving.Gate
  fast : Moving.Gate.Fast code
  apt : ∀ z k i x, Screen.Accept k i.val x → R z k i x →
    Fits (Varying.positive q z) k i x (d z)
  correct : ∀ z k (v : Word) i x, Replay.RealLog (q z) (Varying.positive q z) k x →
    Screen.Accept k i.val x → (R z k i x ↔
      code ((((z,k),v),i.val),reportCode (q z) x) = true ∧
        Cuts.Full (Varying.positive q z) k i x)

def priced (m q d : Nat → Nat) : Rule m q :=
  fun z k i t ↦ Fits (Varying.positive q z) k i t (d z)

def localRule (sz : Sizes S m q r) (time : ComputableInPolyTime d encUnary encUnary) :
    Selects d (priced m q d) where
  code x :=
    let z := x.1.1.1.1
    check (m z) (q z) (Varying.height q z) x.1.1.1.2 x.1.2 (d z) x.2
  fast := by
    have c := ComputableInPolyTime.fst Layers.cardEncoding encBits
    have z := c.fst'.fst'.fst'
    exact check_time (sz.members.comp z) (sz.queries.comp z) (sz.height.comp z)
      c.fst'.fst'.snd' c.snd' (time.comp z) (ComputableInPolyTime.snd _ _)
  apt _ _ _ _ _ := id
  correct z k _ i t run hit := and_comm.trans
    (and_congr (check_value (d z) run hit).symm Iff.rfl)

namespace Selects

variable (u : Selects d R)

open Classical in
noncomputable def trial (_ : Selects d R) (z k : Nat) (i : Wide.Slot (q z))
    (x : Transcript (User (m z))) (j : Fin (2 ^ width (m z) (q z))) : Bool :=
  decide (R z k i x ∧ (Screen.Accept k i.val x →
    probe (Varying.positive q z) k i x (d z) j = true))

theorem trial_iff (z k : Nat) (i : Wide.Slot (q z)) (x : Transcript (User (m z)))
    (j : Fin (2 ^ width (m z) (q z))) :
    u.trial z k i x j = true ↔ R z k i x ∧ (Screen.Accept k i.val x →
      probe (Varying.positive q z) k i x (d z) j = true) := by
  simp only [trial,decide_eq_true_eq]

theorem chosen (z k : Nat) (i : Wide.Slot (q z)) (x : Transcript (User (m z))) :
    (∃ j, u.trial z k i x j = true) ↔ R z k i x := by
  constructor
  · rintro ⟨j,yes⟩
    exact ((u.trial_iff ..).mp yes).1
  intro allow
  by_cases hit : Screen.Accept k i.val x
  · obtain ⟨j,yes⟩ := (hit_iff ..).mpr (u.apt z k i x hit allow)
    exact ⟨j,(u.trial_iff ..).mpr ⟨allow,fun _ ↦ yes⟩⟩
  exact ⟨⟨0,Nat.pow_pos (by decide)⟩,(u.trial_iff ..).mpr ⟨allow,fun yes ↦ (hit yes).elim⟩⟩

theorem dense (z k : Nat) (i : Wide.Slot (q z)) (x : Transcript (User (m z)))
    (hit : Screen.Accept k i.val x) (yes : ∃ j, u.trial z k i x j = true) :
    Lottery.Retry.Dense (4 * d z) (u.trial z k i x) := by
  have on := (u.chosen z k i x).mp yes
  have eq : u.trial z k i x = probe (Varying.positive q z) k i x (d z) := by
    funext j
    rw [Bool.eq_iff_iff,u.trial_iff,and_iff_right on,imp_iff_right hit]
  rw [eq]
  exact frequency (u.apt z k i x hit on)

end Selects

end Ranking

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
