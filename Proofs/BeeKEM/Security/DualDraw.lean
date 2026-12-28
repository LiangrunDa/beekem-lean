module

public import Proofs.BeeKEM.Security.TwoCorrect
public import Proofs.BeeKEM.Security.OperationSet
public import Proofs.BeeKEM.Security.LiveMultiCalls

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Dual

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Suite} {n : Nat} {K : Keys P} {e : P.SK ↪ Bits n}
    {A : Game.Player Bool (Pair.Response P n)} {k q : Nat}

abbrev Draw (P : Suite) := Two.Draw P × Two.Draw P

def get (x : Draw P) (u : Bool) : Two.Draw P := if u then x.2 else x.1

def index (u : Bool) : Nat := if u then 2 else 1

def generate (K : Keys P) (e : P.SK ↪ Bits n) : Data Bool (Draw P) P n where
  anchor := false
  keys _ := K
  initial x u := Two.peer (get x (!u))
  tape x u _ := Two.tape (get x u)
  encode := e

def address (I : Public.Inputs Bool P) (u : Bool) : Public.Root Bool P :=
  ⟨u, index u + 1, Pair.tree I⟩

def permitted (I : Public.Inputs Bool P) (p : Public.Root Bool P) : Prop :=
  ∃ u, p = address I u

def Allowed (K : Keys P) (e : P.SK ↪ Bits n) (k : Nat)
    (A : Game.Player Bool (Pair.Response P n)) (x : Draw P) : Prop :=
  let I := (generate K e).publicInputs x
  I.Multi k A (permitted I)

def Valid (K : Keys P) (x : Draw P) : Prop := ∀ u, Two.Valid K (get x u)

def machine (u : Bool) (opposite : Two.Draw P) (top : P.PK) (vs : Fin 2 → Version P) :
    Public.Inputs Bool P where
  initial a := if a = u then Two.peer opposite else Two.recipient vs
  patch a _ _ := if a = u then patch top vs else Two.publicPatch opposite
  compromise _ _ := []

abbrev Extra (P : Suite) := Unit × Two.Draw P

def simulator (e : P.SK ↪ Bits n) (u : Bool) :
    Simulator Bool P (Side (Extra P) n (index u + 1)) n (index u + 1) 2 :=
  fun w _ top vs ↦
    ⟨index u, w.2, machine u w.1.2 top vs, fun _ _ ↦ e w.1.2.1.1.2.2⟩

def split (u : Bool) (x : Draw P) : Input P (Extra P) Two.width :=
  let y := get x u
  ((y.1.1, y.1.2, get x (!u)), y.2)

variable {x : Draw P}

theorem other_key (K : Keys P) (e : P.SK ↪ Bits n) (x : Draw P) (u : Bool) :
    (generate K e).initial x (!u) = Two.peer (get x u) := by
  simp [generate]

theorem initial_eq (K : Keys P) (e : P.SK ↪ Bits n) (x : Draw P) (u : Bool) :
    ((generate K e).publicInputs x).initial =
      (machine u (get x (!u)) (get x u).1.1.2.1 (Two.framesOf (get x u))).initial := by
  funext a
  cases u <;> cases a <;> simp [Data.publicInputs, generate, machine, Two.recipient_eq]

theorem patch_eq (v : Valid K x) (e : P.SK ↪ Bits n) (a : Bool) :
    let I := (generate K e).publicInputs x
    I.patch a (index a + 1) (Pair.tree I) = Two.publicPatch (get x a) :=
  congrArg Plan.path (Two.plan_eq a _ (other_key K e x a) (v a))

theorem key_eq (v : Valid K x) (e : P.SK ↪ Bits n) (a : Bool) :
    let D := generate K e
    D.rootOutput x (address (D.publicInputs x) a) = e (get x a).1.1.2.2 :=
  congrArg e (v a).root

theorem sample_fits (fill : P.SK) (u : Bool) (v : Valid K x) (ok : Allowed K e k A x)
    (t : Position.Prefix (Bits n) (index u + 1)) :
    (generate K e).Fits A k fill (simulator e u) (index u, x, t) (attach (split u x) t) := by
  let D := generate K e
  let I := D.publicInputs x
  let s := simulator e u (((), get x (!u)), t) (get x u).1.1.1 (get x u).1.1.2.1
    (Two.framesOf (get x u))
  change s.Matches k A (e fill) D (index u, x, t) (e (get x u).1.1.2.2)
  apply Render.multi_match (D := D) (s := s) (x := (index u, x, t)) (A := A) (k := k)
    (roots := permitted I) ok rfl rfl (initial_eq K e x u)
  · rintro _ ⟨a, rfl⟩
    change I.patch a (index a + 1) (Pair.tree I) =
      if a = u then Two.publicPatch (get x u) else Two.publicPatch (get x (!u))
    rw [patch_eq v e a]
    cases a <;> cases u <;> rfl
  · rintro _ ⟨a, rfl⟩ ne
    change index a + 1 - 1 ≠ index u at ne
    change D.rootOutput x (address I a) = e (get x (!u)).1.1.2.2
    rw [key_eq v e a]
    cases a <;> cases u <;> first | rfl | exact (ne rfl).elim
  · rintro _ ⟨a, rfl⟩ eq
    change index a + 1 - 1 = index u at eq
    rw [key_eq v e a]
    cases a <;> cases u <;> first | rfl | contradiction

end Proofs.BeeKEM.Security.Live.Dual
