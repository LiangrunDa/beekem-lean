module

public import Proofs.BeeKEM.Security.PhaseLearningPruneCap
public import Proofs.BeeKEM.Security.CommonPackLink
public import Proofs.BeeKEM.Security.CostPublicReplay

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap

open IdealSecret SingleChallenge Batch.Path
open Wide Wide.Select Wide.Select.Common
open Pack (Feature Labeling Online)
open Pack.Keyed (Policy)
open Neighborhood (Coord)
open HeldOut (Trace)
open Joint (Pair)
open Phase.Auto (Cuts)

open Cost.Exposed (plain_size)

variable {P : Suite} {m q h n Q d : Nat}

section Public

variable {U : Type} [DecidableEq U] (I : Public.Inputs U P) (k : Nat)

theorem retained_eq {s : Option (Public.Group U P)} (room : Cost.Exposed.size s ≤ Q) (x : U) :
    I.retained s k x = I.retained s (cap Q k) x := by
  have pending : [I.initial x].take k = [I.initial x].take (cap Q k) :=
    take_cap k (Nat.succ_le_succ (Nat.zero_le _))
  cases s with
  | none => exact pending
  | some g =>
    have len : (g.inbox x).card ≤ Q := (Finset.card_le_card (g.sub x)).trans room
    simp only [Public.Inputs.retained, pending, archive_cap g.net k x len]

theorem plain_eq {s : Public.State U P} (room : Cost.Exposed.size s.1 ≤ Q) (r : Request U) :
    I.plain k s r = I.plain (cap Q k) s r := by
  cases r with
  | compromise x =>
    simp only [Public.Inputs.plain, Public.Inputs.process, Public.Inputs.snapshot,
      retained_eq I k room x]
  | create _ xs => rcases s with ⟨_ | g, _⟩ <;> cases xs <;> rfl
  | _ => rcases s with ⟨_ | g, _⟩ <;> rfl

end Public

variable (D : Pack.Device P n m) (π : ReadTree.Policy (Bits n)) (k : Nat)

theorem trace_eq (j : Nat) (s : Public.State (User m) P)
    {a : Phase.Play (User m) P n} (lim : a.Within d) (room : Cost.Exposed.size s.1 + d ≤ Q) :
    D.trace π k j s a = D.trace π (cap Q k) j s a := by
  induction a generalizing s j d with
  | stop => rfl
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      have step := plain_size D.src k s r
      have same := plain_eq D.src k (Q := Q) (s := s) (by omega) r
      have tail := ih (D.response π j r (D.src.plain k s r)) (j + r.cost)
        (D.src.plain k s r).state (d := d) (lim _) (by omega)
      simp only [Pack.Device.trace, ← same, tail]

theorem trace_length (j : Nat) (s : Public.State (User m) P)
    {a : Phase.Play (User m) P n} (lim : a.Within d) :
    (D.trace π k j s a).log.length ≤ d := by
  induction a generalizing s j d with
  | stop => exact Nat.zero_le _
  | ask r next ih =>
    cases d with
    | zero => contradiction
    | succ d =>
      simp only [Pack.Device.trace, Transcript.record, List.length_cons, Nat.succ_le_succ_iff]
      split
      · exact ih _ _ _ (lim _)
      exact Nat.zero_le _

variable (M : Mask m q) (hh : 0 < h) (g : MapKey P n) (fill : P.SK)
    {A : Derived.Tagged P n m q} (pad : Bits n) (j : Wide.Slot q) (b : Bool)
    (v : Pack.Input P n m q h) (lim : ∀ a, Game.QueryBound (A a) Q)

include lim

theorem transcript_eq :
    Pack.transcript M hh g fill k A pad j b v =
      Pack.transcript M hh g fill (cap Q k) A pad j b v := by
  simp only [Pack.transcript_eq]
  exact trace_eq _ _ k _ _ (lim _ _) (Nat.zero_add Q).le

theorem transcript_length :
    (Pack.transcript M hh g fill k A pad j b v).log.length ≤ Q := by
  simp only [Pack.transcript_eq]
  exact trace_length _ _ k _ _ (lim _ _)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Cap
