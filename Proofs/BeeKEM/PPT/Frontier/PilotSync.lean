module

public import Proofs.BeeKEM.PPT.Frontier.AfterFinal

@[expose] public section

namespace Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot

open Live Live.Wide Live.Wide.Select Levels Levels.Online IdealSecret
open Public (boundary)

variable {P : Suite} {n m q k cut : Nat} {bits : Nat → Bits n} {D E : Levels.Online.Driver P n m}

private theorem link_from {a : Nat} {qs : List (Query (User m))} (eq : Adaptive.Link a k qs D E)
    (s : Public.State (User m) P) (A : Levels.Online.Plan P n m) {r : Nat}
    (lim : A.Within r) (room : boundary s.1 + r ≤ a)
    (cur : Adaptive.Pending qs D s (D.run k cut bits s A)) :
    D.run k cut bits s A = E.run k cut bits s A := by
  induction r generalizing s A with
  | zero =>
    cases A with
    | stop => rfl
    | ask => contradiction
  | succ r ih =>
    cases A with
    | stop => rfl
    | ask req next =>
      have growth := D.input.plain_growth k s req
      have bound : boundary s.1 ≤ a := by omega
      rcases eq.once bound cur with ⟨same,both⟩ | last
      · rw [D.ask,E.ask,← same,← both]
        refine congrArg (fun t : Transcript (User m) ↦ t.record req (D.input.plain k s req))
          (ih _ _ ?_ (by omega) cur.step)
        unfold Levels.Online.Driver.rest
        split
        · exact lim _
        · trivial
      exact (last.1.not_ge (by omega)).elim

theorem link_run (A : Levels.Online.Plan P n m) (lim : A.Within (q+1))
    (eq : Adaptive.Link (q+2) k (D.run k cut bits (none,∅) A).log D E) :
    D.run k cut bits (none,∅) A = E.run k cut bits (none,∅) A := by
  refine link_from eq (none,∅) A lim ?_ (Adaptive.Pending.start D _)
  change 1 + (q+1) ≤ q+2
  omega

end Proofs.BeeKEM.Security.PPT.Frontier.Fields.Pilot
