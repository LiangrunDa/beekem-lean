module

public import Proofs.BeeKEM.Security.PhasePath
public import Proofs.BeeKEM.Security.PhaseWindow

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {U Ω : Type} {P : Suite} {n k lo hi : Nat}

variable [DecidableEq U]

def Captures (lo hi j k : Nat) (qs : List (Query U)) (x y : Transcript U) : Prop :=
  y.dag = x.dag ∧ y.log = windowFrom lo hi j x.log ∧
    y.guess = (x.guess && (Cost.check x.dag k (qs.reverse ++ x.log)).value)

omit [DecidableEq U] in
theorem entry (lo hi j : Nat) (r : Request U) (a : Public.Frame U P) :
    (send lo hi j r).record a = windowEntry lo hi j (r.record a) := by
  cases r with
  | challenge =>
    by_cases h : lo ≤ j ∧ j < hi <;> simp [send,h,Request.record,windowEntry]
  | _ => rfl

theorem Captures.cons {j : Nat} {qs : List (Query U)} (r : Request U) (a : Public.Frame U P)
    {x y : Transcript U}
    (h : Captures lo hi (j+r.cost) k (r.record a :: qs) x y) :
    Captures lo hi j k qs (x.record r a) (y.record (send lo hi j r) a) := by
  have cost : (if (r.record a).isChallenge then 1 else 0) = r.cost := by cases r <;> rfl
  refine ⟨h.1, ?_, ?_⟩
  · simp only [Transcript.record, windowFrom_cons, entry, cost, h.2.1]
  · simpa only [Transcript.record, List.reverse_cons, List.append_assoc,
      List.singleton_append] using h.2.2

theorem Captures.score {x y : Transcript U} (h : Captures lo hi 0 k [] x y) :
    Game.Accept k true y ↔ Game.Accept k true x := by
  simp only [Game.Accept, h.1, h.2.1, h.2.2, Bool.and_eq_true, List.reverse_nil,
    List.nil_append, Cost.check_iff]
  exact ⟨fun z ↦ ⟨z.2.2,z.2.1⟩, fun z ↦ ⟨window_safe lo hi z.1,z.2,z.1⟩⟩

theorem capture (I : Public.Inputs U P) (out : Public.Root U P → Bits n)
    (t : Nat → Bits n) (k : Nat) (p : Fin lo → Bits n) (b : Bool)
    (a : Play U P n) (s : Public.State U P) (qs : List (Query U)) (j c : Nat)
    (ord : lo ≤ hi) (pos : j < hi → c = j-lo) :
    Captures lo hi j k qs
      (trace I out (cat p t) (switch (boundary lo hi b)) k j s a)
      (trace I out t (fun _ ↦ b) k c s (wrap k hi p s.1 qs j a)) := by
  induction a generalizing s qs j c with
  | stop =>
    rw [wrap, trace, trace]
    refine ⟨rfl, rfl, ?_⟩
    simp only [List.append_nil]
    rfl
  | ask r next ih =>
    rw [wrap, trace, trace]
    dsimp only
    rw [plain_send]
    have aux := advance_full I out t k p b r s j c ord pos
    rw [aux.1, aux.2, responds out p t b r _ j c ord pos]
    apply Captures.cons
    exact ih _ _ _ _ _ (counter _ _ _ _ _ pos)

end Proofs.BeeKEM.Security.Live.Phase
