module

public import Proofs.BeeKEM.Security.CommonPrefixCertified
public import Proofs.BeeKEM.Security.CommonAdaptiveReport

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

abbrev Openings (P : Suite) (n m q : Nat) (X : Type) := Tags P q → Opening P n m X
abbrev Starts (P : Suite) (m q : Nat) := Tags P q → User m → Bool

variable (C : X → Menu m q L) (use : Access m) (k : Nat)
    (mark : Starts P m q) (F : Openings P n m q X)
    (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)
    (A : Derived.Tagged P n m q)

def Good (x : Draw P m q h) : Prop :=
  ∀ y, let tags := Derived.tags x
       let T := F tags
       let i := selected T D f x y (fun _ ↦ false) k
       let u := Public.visible ((D.derived f).game.run (A tags) k (fun _ ↦ false) (x,y))
       Game.Accept k true u → ∃ r,
         Ready (mark tags) ((C i).mask r) D f x y (fun _ ↦ false) k T ∧
           ValidMask use k u ((C i).mask r)

variable (hh : 0 < h) (fill : P.SK) (g : MapKey P n)

def decision (t : Tags P q) : Decision P m q h (Report X m q) :=
  (decideTree (mark t) hh fill g k (F t)).remember

theorem passed {K : Keys P} {e : P.SK ↪ Bits n} (matchKey : Matches g e f)
    {x : Draw P m q h} (v : Wide.Valid K x)
    (good : Good C use k mark F (generate m q h hh K e) f A x) :
    ∀ y, let ans := trace (decision k mark F hh fill g) x
         let u := Public.visible (((generate m q h hh K e).derived f).game.run
           (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
         Game.Accept k true u →
           Decision.check (plan C use k) ans = true ∧ (plan C use k ans.1).ok u = true := by
  intro y ans u score
  obtain ⟨r,pre,valid⟩ := good y score
  have path := works (mark (Derived.tags x)) _ f x y (fun _ ↦ false) k hh fill K e
    (F (Derived.tags x)) pre
  have success := (decide_iff (mark (Derived.tags x)) hh fill g k K e f x y (fun _ ↦ false)
    (F (Derived.tags x)) matchKey v _ _).mpr ⟨rfl,path⟩
  exact approved C use k _ _ _ r u success.1 success.2 valid

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit)

def Replays : Prop := ∀ᵐ x ∂draws S m q h, Good C use k mark F D f A x

theorem supports (reads : ∀ t, Public.Reads (fun a c ↦ use a c = true) (A t)) :
    Supports (plan C use k) (decision k mark F hh fill g) S A :=
  Filter.Eventually.of_forall fun _ _ ↦ ⟨_,sound C use k _,reads _⟩

theorem covers {K : Keys P} {e : P.SK ↪ Bits n} (matchKey : Matches g e f)
    (v : Two.Consistent S K)
    (good : Replays C use k mark F (generate m q h hh K e) f A S) :
    Covers (plan C use k) (decision k mark F hh fill g) S A (generate m q h hh K e) f :=
  ((Wide.valid S m q h v).and good).mono fun _ hx ↦
    passed C use k mark F f A hh fill g matchKey hx.1 hx.2

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive.Prefix
