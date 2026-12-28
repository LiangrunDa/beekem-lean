module

public import Proofs.BeeKEM.Security.PhasePlayer
public import Proofs.BeeKEM.Security.PhaseTape

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

def switch (i : Nat) (j : Nat) : Bool := decide (i ≤ j)
def boundary (lo hi : Nat) (b : Bool) := if b then lo else hi

theorem counter (lo hi j c : Nat) (r : Request U) (pos : j < hi → c = j-lo) :
    j + r.cost < hi → c + (send lo hi j r).cost = j + r.cost - lo := by
  cases r with
  | challenge => simp only [send]; split <;> simp only [Request.cost] <;> omega
  | _ => exact pos

theorem responds (out : Public.Root U P → Bits n) (p : Fin lo → Bits n)
    (t : Nat → Bits n) (b : Bool) (r : Request U) (a : Public.Frame U P)
    (j c : Nat) (ord : lo ≤ hi) (pos : j < hi → c = j-lo) :
    respond p j r (Public.responseAt out t (fun _ ↦ b) c (send lo hi j r) a) =
      Public.responseAt out (cat p t) (switch (boundary lo hi b)) j r a := by
  cases r with
  | challenge =>
    cases eq : a.reply with
    | inl => simp [Public.responseAt, eq, respond]
    | inr z =>
      cases z with
      | none => simp [Public.responseAt, eq, respond]
      | some y =>
        by_cases h : j < lo
        · have lt : j < hi := by omega
          cases b <;>
            simp [Public.responseAt, eq, respond, send, switch, boundary, cat,
              h, Nat.not_le.mpr h, Nat.not_le.mpr lt]
        have ge : lo ≤ j := by omega
        by_cases lt : j < hi
        · cases b <;>
            simp [Public.responseAt, eq, respond, send, switch, boundary, cat,
              h, ge, lt, Nat.not_le.mpr lt, pos lt]
        cases b <;>
          simp [Public.responseAt, eq, respond, send, switch, boundary,
            h, ge, lt, Nat.le_of_not_gt lt]
  | _ => rfl

variable [DecidableEq U]

theorem advance_respond (p : Fin lo → Bits n) (j : Nat) (g : Seen U P)
    (r : Request U) (y : Answer U P n) :
    advance g r (respond p j r y) = advance g r y := by
  cases r with
  | challenge =>
    cases y with
    | inl => rfl
    | inr z =>
      cases z with
      | none => rfl
      | some => simp only [respond]; split <;> rfl
  | _ => rfl

theorem record_respond (p : Fin lo → Bits n) (j : Nat) (g : Seen U P)
    (r : Request U) (y : Answer U P n) :
    record g r (respond p j r y) = record g r y := by
  cases r <;> rfl

end Proofs.BeeKEM.Security.Live.Phase
