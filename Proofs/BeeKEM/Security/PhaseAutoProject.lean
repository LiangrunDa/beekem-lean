module

public import Proofs.BeeKEM.Security.PhaseAutoReport
public import Proofs.BeeKEM.Security.PhaseExchange

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Auto

open MeasureTheory IdealSecret SingleChallenge
open Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Route.Adaptive Wide.Select.Common.Route.Adaptive.Prefix
open Wide.Select.Common.Route.Adaptive.Prefix.Auto

variable {X : Type} {P : Suite} {n m q h L lo : Nat}
    (C : X → Common.Menu m q L) (mark : Starts P m q) (B : Observers P n m q X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (k hi : Nat) (p : Fin lo → Bits n)

def panel (x : Draw P m q h) : Common.Menu m q L :=
  let t := Derived.tags x
  let z := report (mark t) (B t) D f x k hi p (A t)
  ⟨fun r ↦ restrict (mark t) z.2 ((C z.1).mask r), (C z.1).fallback⟩

def served (x : Draw P m q h) (u : Transcript (User m)) : Prop :=
  ∃ r, cover lo hi (Common.all m) k u ((panel C mark B D f A k hi p x).mask r)

theorem served_iff (x : Draw P m q h) (u : Transcript (User m)) :
    served C mark B D f A k hi p x u ↔
      (panel C mark B D f A k hi p x).chosen k (Common.all m) (clip lo hi u) = true :=
  (Phase.chosen_iff _).symm

theorem offers_iff (x : Draw P m q h) {u v : Transcript (User m)}
    (eq : Captures lo hi 0 k [] u v) :
    offers C (Common.all m) k mark B D f (fun t ↦ player k hi p (A t)) x v ↔
      served C mark B D f A k hi p x u := by
  simp only [offers, served, panel, summary_report]
  exact exists_congr fun _ ↦ eq.valid

def uncovered (x : Draw P m q h) (u : Transcript (User m)) : Prop :=
  Game.Accept k true u ∧ ¬ served C mark B D f A k hi p x u

def projected : Set (Coins (Draw P m q h) (Bits n)) :=
  {ω | uncovered C mark B D f A k hi p ω.1
    ((D.derived f).game.run (A (Derived.tags ω.1)) k (switch hi) ω)}

theorem scoring_eq (ord : lo ≤ hi) :
    scoring C k mark B D f (fun t ↦ player k hi p (A t)) =
      attach p ⁻¹' projected C mark B D f A k hi p := by
  ext ω
  have eq := game_capture D f (A (Derived.tags ω.1)) k p false ord ω
  exact and_congr eq.score (not_congr (offers_iff C mark B D f A k hi p ω.1 eq))

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]
    [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

theorem measurable_projected : MeasurableSet (projected C mark B D f A k hi p) := by
  apply FreshTape.sections
  intro x
  exact ((D.derived f).measurable_run (A (Derived.tags x)) k (switch hi)
    (uncovered C mark B D f A k hi p x)).preimage (measurable_const.prodMk measurable_id)

end Proofs.BeeKEM.Security.Live.Phase.Auto
