module

public import Proofs.BeeKEM.PPT.Frontier.RankFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.HistoryClient

open Cslib Turing.MultiTapeTM
open Live Live.Wide Live.Wide.Select
open Live.Phase.Learning.BatchFit.Prune.Sampling (Setup)
open Levels Agreement

variable {P : Nat → Suite} {bits : Nat → Nat} {M : Nat}

theorem long_enough (S : Setup P bits) (W : Wire P) (z : Nat)
    (v : Snapshot (User M) (P z)) :
    v.held.length ≤ (responseCode S W z (.inl (.snapshot v))).length := by
  have h := length_le_length_encList encBits (v.held.map (pairCode S W z))
  rw [List.length_map] at h
  simp only [responseCode, replyCode, labelWord, snapshotCode, localWord, TreeStack.size_pair]
  omega

private theorem trim_eq (S : Setup P bits) (W : Wire P) (z d : Nat) (p : Veil.Plan (User M))
    (x : User M) (y : Response (User M) (P z) (bits z))
    (eq : (p d x).value = (responseCode S W z y).length+1) :
    Veil.trim p d (.compromise x) y = y := by
  cases y with
  | inr => rfl
  | inl y =>
    cases y with
    | snapshot v =>
      rw [Veil.trim, eq, List.take_of_length_le (Nat.le_succ_of_le (long_enough S W z v))]
    | _ => rfl

theorem answer_eq (S : Setup P bits) (W : Wire P) (z : Nat) (a d : Nat)
    (g : Veil.Cache (User M) (P z)) (r : Request (User M))
    (y : Response (User M) (P z) (bits z)) :
    Veil.answer (fun _ x ↦ ⟨if VisibleRoute.Prefix.index d x < a ∨
      VisibleRoute.lit (Veil.blank g x) = true then (responseCode S W z y).length+1 else 0,1⟩)
      d g r y = VisibleRoute.Prefix.answer a d g r y := by
  cases r with
  | compromise x =>
    rw [Veil.answer, VisibleRoute.Prefix.answer, VisibleRoute.answer]
    by_cases early : VisibleRoute.Prefix.index d x < a
    · simp only [early, true_or, ite_true, Nat.succ_ne_zero, ite_false]
      exact trim_eq S W z d _ x y (ite_eq_left (.inl early))
    by_cases lit : VisibleRoute.lit (Veil.blank g x) = true
    · simp only [early, lit, or_true, ite_true, Nat.succ_ne_zero, ite_false]
      exact trim_eq S W z d _ x y (ite_eq_left (.inr lit))
    · simp [early, lit]
  | _ => rfl

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.HistoryClient
