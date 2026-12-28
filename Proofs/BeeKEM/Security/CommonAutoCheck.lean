module

public import Proofs.BeeKEM.Security.CommonAutoSame
public import Proofs.BeeKEM.Security.CommonRouteRisk

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

abbrev Observers (P : Suite) (n m q : Nat) (X : Type) := Tags P q → Observer P n m X

variable (C : X → Menu m q L) (use : Access m) (k : Nat)
    (mark : Starts P m q) (B : Observers P n m q X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)

def offers (x : Draw P m q h) (u : Transcript (User m)) : Prop :=
  let t := Derived.tags x
  let p := summary (mark t) (B t) D f x k (A t)
  ∃ r, ValidMask use k u (restrict (mark t) p.2 ((C p.1).mask r))

def covered (x : Draw P m q h) : Prop :=
  ∀ y,
    let u := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
    Game.Accept k true u → offers C use k mark B D f A x u

variable (hh : 0 < h) (fill : P.SK) (g : MapKey P n)
    {K : Keys P} {e : P.SK ↪ Bits n}

def trees : Policy P m q h (Report X m q) :=
  decision k mark (fun t ↦ opening (mark t) (B t) (A t)) hh fill g

local notation "G" => generate m q h hh K e
local notation "T" => trees k mark B A hh fill g
local notation "J" => plan C use k

theorem applied_iff (matchKey : Matches g e f) {x : Draw P m q h} (v : Wide.Valid K x)
    (u : Transcript (User m)) :
    Decision.check J (trace T x) = true ∧ (J (trace T x).1).ok u = true ↔
      offers C use k mark B G f A x u := by
  let t := Derived.tags x
  let y := fun (_ : Nat) (_ : Fin n) ↦ false
  let w := fun _ : Nat ↦ false
  unfold offers
  dsimp only
  rw [summary_eq _ _ _ _ _ y w]
  exact adjusted_iff (mark t) hh fill g k K e f x y w (opening (mark t) (B t) (A t))
    matchKey v (readable _ _ _ _ _ _ _ _ _) C use u

theorem outside_iff (matchKey : Matches g e f) {x : Draw P m q h} (v : Wide.Valid K x) :
    x ∉ exposed (route J T) (extend J) G f A ↔ covered C use k mark B G f A x := by
  simp only [exposed_iff, accepted, covered, applied_iff C use k mark B f A hh fill g matchKey v]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

def Checked : Prop := ∀ᵐ x ∂draws S m q h, covered C use k mark B D f A x

theorem checked_iff (matchKey : Matches g e f) (v : Two.Consistent S K) :
    Checked C use k mark B G f A S ↔ Covers J T S A G f := by
  have aux := Wide.valid S m q h v
  constructor
  · intro yes
    refine (aux.and yes).mono fun x hx ↦ ?_
    intro y u score
    exact (applied_iff C use k mark B f A hh fill g matchKey hx.1 u).mpr (hx.2 y score)
  · intro yes
    refine (aux.and yes).mono fun x hx ↦ ?_
    intro y u score
    exact (applied_iff C use k mark B f A hh fill g matchKey hx.1 u).mp (hx.2 y score)

theorem risk_eq (matchKey : Matches g e f) (v : Two.Consistent S K) :
    risk (route J T) (extend J) G f A S =
      (draws S m q h).real {x | ¬ covered C use k mark B G f A x} := by
  apply congrArg ENNReal.toReal
  apply measure_congr
  exact (Wide.valid S m q h v).mono fun x hx ↦
    (not_iff_comm.mp (outside_iff C use k mark B f A hh fill g matchKey hx)).symm

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix.Auto
