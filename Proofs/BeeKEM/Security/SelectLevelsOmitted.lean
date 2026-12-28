module

public import Proofs.BeeKEM.Security.SelectLevelsWatch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

namespace Groups

variable {L : Nat} (G : Groups m q L) (hh : 0 < h) (K : Keys P) (e : P.SK ↪ Bits n)
    (f : Transform (Draw P m q h) n) (k : Nat) (A : Derived.Tagged P n m q)
    (i : Slot q)

def omitted (x : Draw P m q h) (t : Transcript (User m)) : Prop :=
  Screen.Accept k i.val t ∧ ¬ (G.profile (G.part i t)).Admitted hh k t (HeaderLog.equalities (table x))

variable (limit : ∀ tags, Game.QueryBound (A tags) (q+1)) (room : Nat.clog 2 (q+2) < h)

include limit room in
theorem missed_iff (b : Bool) (w : Trial P n m q h) :
    w ∈ G.missed hh K e f k A i b ↔ G.omitted hh k i w.1 (outcome hh K e f k A i b w) := by
  let D := generate m q h hh K e
  let t := outcome hh K e f k A i b w
  let p := ReadTree.cut (FlexEnd.At.cut i b) w.2
  let V := fun r ↦ Screen.view D f k (watched (G.profile r) A w.1) w.1 p
  have yes (r : Fin L) : (V r).guess = true ↔
      t.guess = true ∧ (G.profile r).Admitted hh k t (HeaderLog.equalities (table w.1)) :=
    watched_true _ hh K e f k A w.1 p limit room
  rw [missed,Set.mem_iUnion]
  constructor
  · rintro ⟨r,hit,no⟩
    change accept G.part k i r t at hit
    refine ⟨hit.1, fun ok ↦ no ?_⟩
    change (G.profile (G.part i t)).Admitted hh k t _ at ok
    rw [hit.2] at ok
    have eq : V r = t := watched_positive _ hh K e f k A w.1 p ((yes r).mpr ⟨hit.1.1.2,ok⟩)
    change accept G.part k i r (V r)
    exact eq.symm ▸ hit
  · rintro ⟨hit,no⟩
    refine ⟨G.part i t,⟨hit,rfl⟩,fun retained ↦ no ?_⟩
    exact ((yes _).mp retained.1.1.2).2

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

noncomputable def originalRate (event : Draw P m q h → Transcript (User m) → Prop) (b : Bool) : ℝ :=
  (law (draws S m q h) (uniform n)).real
    (Endpoint.actual (generate m q h hh K e) f (fun x ↦ A (Derived.tags x)) k event b)

variable [Countable P.PK] [Countable P.SK] [Countable P.DK] [Countable P.Coins]
    [MeasurableSingletonClass P.PK] [MeasurableSingletonClass P.SK]
    [MeasurableSingletonClass P.DK] [MeasurableSingletonClass P.Coins]

open Phase.Private.Single
variable (locked : ∃ d : Target.Choice m q, i = d.2.2.1 ∧ ∀ tags, Target.Before d (A tags))

include limit room locked in
theorem missed_original :
    G.missedRate hh K e f k A i S = originalRate hh K e f k A S (G.omitted hh k i) := by
  obtain ⟨d,rfl,before⟩ := locked
  funext b
  unfold missedRate originalRate Measure.real
  rw [Endpoint.law_eq _ _ _ _ d _ _ (fun x ↦ before _) (fun x ↦ limit _)]
  congr 2
  ext w
  exact G.missed_iff hh K e f k A _ limit room b w

end Groups

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels
