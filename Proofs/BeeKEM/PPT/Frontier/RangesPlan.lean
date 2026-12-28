module

public import Proofs.BeeKEM.PPT.Frontier.RangesList
public import Proofs.BeeKEM.PPT.Frontier.RangesBudget

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields

open Cslib Turing.MultiTapeTM ComputableInPolyTime
open Live Live.Wide Live.Wide.Select
open Levels Levels.Online
open Levels.Online.Adaptive (Policy Listing)
open Phase.Learning.BatchFit.Prune.Sampling (Setup)

namespace Ranges

variable {M Q d : Nat}

variable {P : Nat → Suite} {bits m q r : Nat → Nat} {σ : Nat → Type}
    {S : Setup P bits} {W : Wire P} {p : Inputs S W m q r}
    {T : Phase.Private.Tagged P bits m q σ r}
    {z : Nat}

open Phase.Private (count flexPlayer totalFlex)
open Moving (available)
open After (OnAccept missed)
open Records.Digits (full)
open Layers (Seat card cardEncoding)

def length (m q : Nat → Nat) (d z : Nat) := width (m z) (q z) d

noncomputable def plans (m q r : Nat → Nat) (d : Nat) :
    Moving.Plans m q (length m q d) r :=
  fun z _ _ _ ↦ ⟨fun j ↦ policy (m z) (q z) d j.val, fun _ _ ↦ false⟩

def cheap (m q r : Nat → Nat) (d : Nat) : Records.Criteria m q r :=
  fun z k _ i t ↦ Cuts.Full (Varying.positive q z) k i t ∧
    RunBook.price (Varying.positive q z) k i t ≤ d

theorem price_iff (m q r : Nat → Nat) (d z k : Nat) (a : Fin (count r z))
    (i : Wide.Slot (q z)) (t : Transcript (User (m z)))
    (run : Replay.RealLog (q z) (Varying.positive q z) k t) (hit : Screen.Accept k i.val t) :
    available (plans m q r d) z k a i t ↔ cheap m q r d z k a i t := by
  rw [cheap, ← RunBook.exact_price d run hit]
  constructor
  · rintro ⟨j,ok⟩
    exact ⟨book (m z) (q z) d j.val,ok⟩
  rintro ⟨v,ok⟩
  obtain ⟨j,rfl⟩ := onto v
  exact ⟨j,ok⟩

theorem affordable {h k : Nat} {hh : 0 < h} {i : Wide.Slot Q} {t : Transcript (User M)}
    (run : Replay.RealLog Q hh k t) (hit : Screen.Accept k i.val t) (ok : Cuts.Full hh k i t)
    (le : (RunBook.counters t).card ≤ d ∨ (LeafChoice.exposed t).card + i.val/(k+1) ≤ d) :
    RunBook.price hh k i t ≤ d := by
  rcases le with few|little
  · exact (RunBook.price_counters ok run).trans few
  exact (price_min run hit ok).trans ((min_le_right _ _).trans little)

end Ranges

end Proofs.BeeKEM.Security.PPT.Frontier.Fields
