module

public import Proofs.BeeKEM.Security.CommonRouteCensusConcrete

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

open Mass (Strong any admits_any)

theorem blank_strong (use : User m → Nat → Prop) :
    Strong (blank m q k L M) (any m) use := by
  have no (r : Fin L) (t) : ¬ (Mass.probe (blank m q k L M) (any m) r).Accept t :=
    fun yes ↦ Bool.false_ne_true ((Mass.probe_iff _ _ _ _).mp yes).1.2
  exact ⟨admits_any, fun _ _ _ yes ↦ (Bool.false_ne_true yes).elim,
    fun r t yes ↦ (no r t yes).elim, fun r t _ yes ↦ (no r t yes).elim⟩

variable (C : X → Menu m q L) (k : Nat)

def rules := extend (plan C (all m) k)

theorem strong (i : Option (Report X m q)) :
    Strong (rules C k i) (any m) (fun a c ↦ all m a c = true) := by
  rcases i with _ | ⟨_ | x, log⟩
  · exact blank_strong _
  · exact blank_strong _
  · exact Mass.menu (adjust log (C x)) _ _ admits_any

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (mark : Starts P m q) (B : Observers P n m q X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q) (S : Sources P Unit)
    (hh : 0 < h) (fill : P.SK) (g : MapKey P n)
    {K : Keys P} {e : P.SK ↪ Bits n}

theorem audit (R : Branch P m q h (Option (Report X m q))) :
    Census.Audit R (rules C k) (any m) S A :=
  ⟨admits_any,fun i ↦ (strong C k i).count,
    Filter.Eventually.of_forall fun _ ↦ ⟨_,strong C k _,read_all _⟩⟩

def missing (b : Bool) : Set (Coins (Draw P m q h) (Bits n)) :=
  Census.test D f A k (fun x u ↦ ¬ offers C (all m) k mark B D f A x u) b

noncomputable def expected : ℝ :=
  (law (draws S m q h) (uniform n)).real (missing C k mark B D f A false)

local notation "G" => generate m q h hh K e
local notation "T" => trees k mark B A hh fill g
local notation "J" => plan C (all m) k

theorem expected_eq (matchKey : Matches g e f) (v : Two.Consistent S K) :
    Census.penalty (route J T) (rules C k) (any m) G f A S =
      expected C k mark B G f A S := by
  rw [Census.penalty_all]
  apply measureReal_congr
  have fst : MeasurePreserving Prod.fst (law (draws S m q h) (uniform n)) (draws S m q h) :=
    measurePreserving_fst
  filter_upwards [fst.quasiMeasurePreserving.ae (Wide.valid S m q h v)] with ω valid
  let u := Public.visible ((Data.derived G f).game.run (A (Derived.tags ω.1)) k (fun _ ↦ false) ω)
  let a := (rules C k (route J T ω.1)).ok (Mass.positive u)
  have yes : a = true ↔ offers C (all m) k mark B G f A ω.1 u :=
    (accepted J T ω.1 (Mass.positive u)).trans
      (applied_iff C (all m) k mark B f A hh fill g matchKey valid _)
  change (true = true ∧ a = false) ↔ ¬ offers C (all m) k mark B G f A ω.1 u
  rw [← yes]
  cases a <;> simp

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
