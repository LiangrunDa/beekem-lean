module

public import Proofs.BeeKEM.Security.CommonAdaptiveDecision

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

abbrev Policy (P : Suite) (m q h : Nat) (X : Type) :=
  Tags P q → Decision P m q h X

variable (J : X → Design m q k L M) (T : Policy P m q h X)

def trace (x : Draw P m q h) := (T (Derived.tags x)).eval (tape x)

def route : Branch P m q h (Option X) :=
  tagged (fun t ↦ Decision.certified J (T t))

def original (U : Decision P m q h X) (_ : Fin L) : RawPick P m q h (Option X) :=
  choose (Decision.certified J U)

def exported (_ : Fin L) : FlexPick P m q h (Option X) :=
  dispatch (fun t ↦ Decision.certified J (T t))

theorem stable : Uniform (route J T) (extend J) :=
  fun r ↦ tags_stable fun t ↦ (T t).valid J r

theorem raw_match (K : Keys P) (U : Decision P m q h X) (r : Fin L) :
    RawMatch (route J (fun _ ↦ U)) (branch (extend J) r) K (original J U r) :=
  (U.valid J r).raw K

theorem flex_match (K : Keys P) (r : Fin L) :
    FlexMatch (route J T) (branch (extend J) r) K (exported J T r) :=
  tags_match (fun t ↦ (T t).valid J r) K

theorem route_eq (x : Draw P m q h) :
    route J T x = if Decision.check J (trace T x) then some (trace T x).1 else none := rfl

theorem accepted (x : Draw P m q h) (t : Transcript (User m)) :
    (extend J (route J T x)).ok t = true ↔
      Decision.check J (trace T x) = true ∧ (J (trace T x).1).ok t = true := by
  rw [route_eq]
  cases Decision.check J (trace T x) <;> simp [extend, blank]

variable [MeasurableSpace P.PK] [MeasurableSpace P.SK]
    [MeasurableSpace P.DK] [MeasurableSpace P.Coins]

variable (S : Sources P Unit) (A : Derived.Tagged P n m q)

def Supports : Prop :=
  ∀ᵐ x ∂draws S m q h, Decision.check J (trace T x) = true →
    ∃ use, Sound (J (trace T x).1) use ∧ Public.Reads use (A (Derived.tags x))

theorem reads (ok : Supports J T S A) : Reads (route J T) (extend J) S A := by
  refine ok.mono fun x hx ↦ ?_
  rw [route_eq]
  split
  · exact hx ‹_›
  · exact ⟨_, blank_sound _, Public.Reads.all _⟩

variable (D : Data (User m) (Draw P m q h) P n) (f : Transform (Draw P m q h) n)

def Covers : Prop :=
  ∀ᵐ x ∂draws S m q h, ∀ y,
    let t := Public.visible ((D.derived f).game.run (A (Derived.tags x)) k (fun _ ↦ false) (x,y))
    Game.Accept k true t →
      Decision.check J (trace T x) = true ∧ (J (trace T x).1).ok t = true

theorem covers_iff : Covers J T S A D f ↔ Full (route J T) (extend J) D f A S := by
  simp only [Covers, Full, accepted]

variable (C : X → Menu m q L) (use : X → Access m) (k : Nat)

theorem menu (ok : ∀ᵐ x ∂draws S m q h,
    Decision.check (menus C use k) (trace T x) = true →
      Public.Reads (fun a c ↦ use (trace T x).1 a c = true) (A (Derived.tags x))) :
    Supports (menus C use k) T S A :=
  ok.mono fun x hx pass ↦ ⟨_, (C (trace T x).1).sound k (use (trace T x).1), hx pass⟩

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive
