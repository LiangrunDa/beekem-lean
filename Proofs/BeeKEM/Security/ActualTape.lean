module

public import Proofs.BeeKEM.Security.LiveGuardMoves
public import Proofs.BeeKEM.Security.OperationOnce

@[expose] public section

namespace Proofs.BeeKEM.Security.Live

open IdealSecret SingleChallenge

variable {U Ω T V : Type} {P : Suite} {n : Nat}

namespace Public

open ReadTree

variable {i : Nat} {t y y' : Nat → Bits n} {z : Bits n} {passed : Bool}
    {d : ReadTree (Bits n) T} {ops ord : Nat → Prop}

def Follows (i : Nat) (t : Nat → Bits n) (z : Bits n) (y : Nat → Bits n) :
    Bool → ReadTree (Bits n) T → Prop
  | _, .stop _ => True
  | b, .reveal e x go => e ≠ i ∧ Follows i t z y b (go x)
  | b, .ask e j x go =>
    (e = i → b = false) ∧ y j = (if e = i then z else cut i t e j x) ∧
      Follows i t z y (if e = i then true else b) (go (y j))

theorem Follows.change (h : Follows i t z y passed d) (fresh : d.Fresh (fun _ j ↦ j) ord)
    (eq : ∀ j, ord j → y' j = y j) : Follows i t z y' passed d := by
  induction d generalizing ord passed with
  | stop => trivial
  | reveal e x go ih => exact ⟨h.1, ih _ h.2 (fresh _) eq⟩
  | ask e j x go ih =>
    rw [Follows, eq j fresh.1]
    exact ⟨h.1, h.2.1, ih _ h.2.2 (fresh.2 _) (fun l hl ↦ eq l hl.1)⟩

theorem Follows.map (h : Follows i t z y passed d) (f : T → V) :
    Follows i t z y passed (mapResult f d) := by
  induction d generalizing passed with
  | stop => trivial
  | reveal _ x _ ih => exact ⟨h.1, ih x h.2⟩
  | ask _ j _ _ ih => exact ⟨h.1, h.2.1, ih (y j) h.2.2⟩

theorem actualTape {r : T} (once : d.Once ops)
    (fresh : d.Fresh (fun _ j ↦ j) ord) (used : passed = true → ¬ ops i)
    (hit : observe i t z passed d = some r) :
    ∃ y, Follows i t z y passed d ∧ d.eval (indexed (fun _ j ↦ j) y) = r := by
  induction d generalizing ops ord passed with
  | stop a =>
    cases passed <;> simp [observe, eval, continuation, probe] at hit
    exact ⟨fun _ ↦ z, trivial, hit⟩
  | reveal e x go ih =>
    have ne : e ≠ i := by
      rintro rfl
      cases passed
      · simp [observe, continuation, probe] at hit
      · exact used rfl once.1
    have step : observe i t z passed (go x) = some r := by
      cases passed <;> simpa [observe, eval, continuation, probe, ne] using hit
    obtain ⟨y, follows, result⟩ := ih x (once.2 x) (fresh x) (fun b w ↦ used b w.1) step
    exact ⟨y, ⟨ne, follows⟩, result⟩
  | ask e j x go ih =>
    let v := if e = i then z else cut i t e j x
    let b := if e = i then true else passed
    have first : e = i → passed = false := by
      rintro rfl
      exact Bool.eq_false_iff.mpr fun h ↦ used h once.1
    have skip : b = true → ¬ (ops i ∧ i ≠ e) := by
      intro eq a
      exact used (by simpa [b, Ne.symm a.2] using eq) a.1
    have step : observe i t z b (go v) = some r := by
      by_cases h : e = i
      · simpa [observe, first h, b, v, continuation, probe, h] using hit
      · cases passed <;> simpa [observe, b, v, eval, continuation, probe, h] using hit
    obtain ⟨y, follows, result⟩ := ih v (once.2 v) (fresh.2 v) skip step
    let y' := Function.update y j v
    have eq (l : Nat) (a : ord l ∧ l ≠ j) : y' l = y l :=
      Function.update_of_ne a.2 _ _
    have atj : y' j = v := Function.update_self _ _ _
    refine ⟨y', ?_, ?_⟩
    · rw [Follows, atj]
      exact ⟨first, rfl, follows.change (fresh.2 v) eq⟩
    · rw [eval, show indexed (fun _ o ↦ o) y' e j x = v from atj]
      exact ((fresh.2 v).congr eq).trans result

end Public

end Proofs.BeeKEM.Security.Live
