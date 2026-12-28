module

public import Proofs.BeeKEM.Security.PhaseTrafficFrontierUsers
public import Proofs.BeeKEM.Security.CommonPackCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Traffic

open Wide Wide.Select
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}

namespace Frontier

open Wide.Select.Common.Pack

variable {r h : Nat}

def Policy {P : Suite} {n : Nat} (r : Nat) (A : Wide.Player P n m) : Prop :=
  Allowed A ∧ Bounded r A

theorem Policy.all {P : Suite} {n : Nat} {A : Wide.Player P n m}
    (ok : Allowed A) : Policy (m+1) A :=
  ⟨ok,bounded_all _⟩

theorem Policy.of_form {P : Suite} {n : Nat} {A : Wide.Player P n m}
    {F : Syntax.Form (User m)} (ok : verify F = true)
    (size : budget F ≤ r) (played : F.Allows A) : Policy r A :=
  ⟨allowed_of_verify ok played,bounded_of_budget played size⟩

open MeasureTheory Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat} {r : Nat}

def width (m q : Nat → Nat) (r : Nat) : Nat → Nat := fun z ↦ groups (m z) (q z) r

theorem width_poly (pm : PolyBound m) (pq : PolyBound q) (r : Nat) :
    PolyBound (width m q r) := by
  have p := pq.add (PolyBound.const 2)
  have a := (pm.add (PolyBound.const 1)).mul p
  have powers (l : Nat) : PolyBound (fun z ↦ ((m z+1)*(q z+2))^l) := by
    induction l with
    | zero => simp only [pow_zero]; exact PolyBound.const 1
    | succ l ih => simp only [pow_succ]; exact ih.mul a
  exact p.mul (powers r)

def tables (m q : Nat → Nat) (r : Nat) : ∀ z, Nat → Online (m z) (q z) (width m q r z) :=
  fun z _ ↦ program (m z) (q z) r

def schedule (m q : Nat → Nat) (r : Nat) : Online.Schedule m q (width m q r) :=
  Online.including (fun _ ↦ positive ..) (tables m q r)

theorem reads (A : Derived.Actors P bits m q) (r : Nat) : (schedule m q r).Reads A :=
  Online.Schedule.reads_all _ (fun _ _ ↦ rfl) A

theorem supported {Ω : Type} {W : Suite} {u b : Nat}
    (D : Data (User u) Ω W b) (f : Transform Ω b) (A : Wide.Player W b u)
    (k : Nat) (w : Nat → Bool) (ω : SingleChallenge.Coins Ω (IdealSecret.Bits b))
    (q r : Nat) :
    let t := Public.visible ((D.derived f).game.run A k w ω)
    Ready q t → Few r q t → BeePred t.dag k t.log →
      ∃ i : Fin (groups u q r), Common.ValidMask (Common.all u) k t (select i t) := by
  intro v ready few safe
  obtain ⟨idx,good⟩ := derived D f A k w ω q r few ready
  exact ⟨idx,good k safe (Common.all _)⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z))
    (e : ∀ z, (P z).SK ↪ IdealSecret.Bits (bits z)) (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Scoped (r : Nat) : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := Public.visible ((D.derived (f z)).game.run (A z (Derived.tags x)) k
      (fun _ ↦ false) (x,y))
    Game.Accept k true t → Ready (q z) t ∧ Few r (q z) t

theorem sufficient (ok : Scoped hh K e S f A r) :
    (schedule m q r).Covered hh K e S f A := by
  intro z k pos
  refine (ok z k pos).mono fun x good y scored ↦ ?_
  obtain ⟨existsReady,few⟩ := good y scored
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact supported D (f z) _ k (fun _ ↦ false) (x,y) (q z) r existsReady few scored.1

theorem of_policy (ok : ∀ z tags, Policy r (A z tags)) : Scoped hh K e S f A r := by
  intro z k _
  refine ae_of_all _ fun x y _ ↦ ?_
  obtain ⟨guard,bounded⟩ := ok z (Derived.tags x)
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact ⟨ready_derived D (f z) k (fun _ ↦ false) (x,y) guard _,
    bounded.few (D.derived (f z)).game k (x,y) (fun _ ↦ false) _⟩

theorem covered (ok : ∀ z tags, Policy r (A z tags)) :
    (schedule m q r).Covered hh K e S f A :=
  sufficient hh K e S f A (of_policy hh K e S f A ok)

end Frontier
end Traffic
end Proofs.BeeKEM.Security.Live.Phase
