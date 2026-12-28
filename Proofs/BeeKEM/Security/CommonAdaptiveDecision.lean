module

public import Proofs.BeeKEM.Security.CommonAdaptiveBranch

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {X : Type} {P : Suite} {n m q h k L M : Nat}

def blank (m q k L M : Nat) : Design m q k L M where
  ok _ := false
  choose _ _ := false
  mask _ := ⟨fun _ ↦ false, fun _ ↦ false⟩
  count _ _ yes := by contradiction

def extend (J : X → Design m q k L M) : Option X → Design m q k L M
  | none => blank m q k L M
  | some i => J i

theorem blank_sound (use : User m → Nat → Prop) :
    Sound (blank m q k L M) use := by
  have no (r : Fin L) (t) : ¬ (cell (blank m q k L M) r).Accept t :=
    fun yes ↦ Bool.false_ne_true ((cell_iff _ _ _).mp yes).1.2
  exact ⟨fun r t yes ↦ (no r t yes).elim, fun r t _ yes ↦ (no r t yes).elim⟩

inductive Decision (P : Suite) (m q h : Nat) (X : Type)
  | done (i : X)
  | ask (a : Field m q) (next : a.Answer P h → Decision P m q h X)

namespace Decision

def eval : Decision P m q h X → Inputs P m q h → X × List (Field m q)
  | .done i, _ => (i, [])
  | .ask a next, w =>
    let ans := eval (next (w a)) w
    (ans.1, a :: ans.2)

variable (T : Decision P m q h X)

theorem replay {x y : Inputs P m q h} {N : Mask m q}
    (allowed : ∀ a ∈ (T.eval x).2, a.allowed N = true)
    (agree : Agree N x y) : T.eval x = T.eval y := by
  induction T with
  | done => rfl
  | ask a next ih =>
    simp only [eval] at allowed ⊢
    have first := agree a (allowed a List.mem_cons_self)
    rw [← first, ih (x a) (fun b hb ↦ allowed b (List.mem_cons_of_mem _ hb))]

variable (J : X → Design m q k L M)

def check (result : X × List (Field m q)) : Bool :=
  result.2.all fun a ↦ (List.finRange L).all fun r ↦ a.allowed ((J result.1).mask r)

def certified (J : X → Design m q k L M) (T : Decision P m q h X)
    (w : Inputs P m q h) : Option X :=
  let ans := T.eval w
  if check J ans then some ans.1 else none

theorem check_iff (result : X × List (Field m q)) :
    check J result = true ↔ ∀ a ∈ result.2, ∀ r, a.allowed ((J result.1).mask r) = true := by
  simp [check]

theorem certified_iff (w : Inputs P m q h) (i : X) :
    certified J T w = some i ↔ check J (T.eval w) = true ∧ (T.eval w).1 = i := by
  simp [certified]

theorem valid (r : Fin L) : Local (branch (extend J) r) (certified J T) := by
  rintro (_ | i) j on x y agree hit
  · exact (Bool.false_ne_true on).elim
  · obtain ⟨ok, rfl⟩ := (T.certified_iff J x i).mp hit
    have eql := T.replay (N := (J (T.eval x).1).mask r)
      (fun a ha ↦ (check_iff J _).mp ok a ha r) agree
    rw [T.certified_iff, ← eql]
    exact ⟨ok, rfl⟩

end Decision

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Route.Adaptive
