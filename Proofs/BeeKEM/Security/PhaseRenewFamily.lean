module

public import Proofs.BeeKEM.Security.PhaseRenewGate
public import Proofs.BeeKEM.Security.CommonPackCoverage

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase

namespace Renew

open Wide Wide.Select Wide.Select.Common.Pack
open Timing

variable {m q k d e : Nat} {x a b : User m} {i j : Wide.Slot q}
    {s : View} {qs : List (Query (User m))} {g : DAG} {t : Transcript (User m)}
    {use : Common.Access m}

open MeasureTheory IdealSecret SingleChallenge Batch.Path
open scoped ENNReal

variable {P : Nat → Suite} {bits m q h : Nat → Nat}

abbrev Rules (m : Nat → Nat) := ∀ z : Nat, Nat → Policy (m z)

def rules (R : Rules m) (q : Nat → Nat) (z k : Nat) : Online (m z) (q z) 1 :=
  program (R z k) (q z)

def scheme (R : Rules m) (q : Nat → Nat) : Online.Schedule m q (fun _ ↦ 1) :=
  Online.including (fun _ ↦ Nat.zero_lt_one) (rules R q)

theorem reads (R : Rules m) (A : Derived.Actors P bits m q) : (scheme R q).Reads A :=
  Online.Schedule.reads_all _ (fun _ _ ↦ rfl) A

variable (R : Rules m)

def Preflight (A : Derived.Actors P bits m q) : Prop :=
  ∀ z k, 1 ≤ k → ∀ tags (I : Public.Inputs (User (m z)) (P z))
    (out : Public.Root (User (m z)) (P z) → Bits (bits z)) (p : ReadTree.Policy (Bits (bits z))),
    let t := (((I.tree (A z tags) k).fill out).eval p)
    Game.Accept k true t → verify (R z k) t.dag t.log = true

variable (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

def Scored : Prop :=
  ∀ z k, 1 ≤ k → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), ∀ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := (D.derived (f z)).game.run (A z (Derived.tags x)) k (fun _ ↦ false) (x,y)
    Game.Accept k true t → Trace (R z k) t.dag t.log

def Rare : Prop :=
  UniformSmall fun z k ↦ draws (S z) (m z) (q z) (h z) {x | ∃ y,
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let t := (D.derived (f z)).game.run (A z (Derived.tags x)) k (fun _ ↦ false) (x,y)
    Game.Accept k true t ∧ verify (R z k) t.dag t.log = false}

variable {R hh K e S f A}

theorem Preflight.scored (ok : Preflight R A) : Scored R hh K e S f A := by
  intro z k pos
  refine ae_of_all _ fun x y ↦ ?_
  intro D t good
  let T := Public.visible t
  have h : Game.Accept k true T := good
  have claim : verify (R z k) T.dag T.log = true := by
    unfold T t at h ⊢
    rw [D.derived_tree] at h ⊢
    exact ok z k pos _ _ _ _ h
  exact verify_iff.mp claim

theorem Scored.covered (ok : Scored R hh K e S f A) : (scheme R q).Covered hh K e S f A := by
  intro z k pos
  refine (ok z k pos).mono fun x passed y ↦ ?_
  intro D t good
  exact ⟨0,applicable D (f z) _ _ _ _ (passed y) good⟩

theorem Scored.rare (ok : Scored R hh K e S f A) : Rare R hh K e S f A := by
  refine ⟨_,Negligible.zero,?_⟩
  intro z k pos
  apply le_of_eq
  apply measure_eq_zero_iff_ae_notMem.mpr
  exact (ok z k pos).mono fun _ pass ⟨y,good,no⟩ ↦
    Bool.false_ne_true (no.symm.trans (verify_iff.mpr (pass y good)))

theorem Rare.transfer (ok : Rare R hh K e S f A) : (scheme R q).Rare hh K e S f A := by
  refine UniformSmall.mono ok fun z k _ ↦ measure_mono ?_
  rintro x ⟨y,good,no⟩
  refine ⟨y,good,Bool.eq_false_iff.mpr fun yes ↦ no ?_⟩
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  exact ⟨0,applicable (R := R z k) D (f z) (A z (Derived.tags x)) k
    (fun _ ↦ false) (x,y) (fun _ ↦ verify_iff.mp yes) good⟩

abbrev Config (m : Nat → Nat) := ∀ z, Policy (m z)

def preset (C : Config m) : Rules m := fun z _ ↦ C z

def filtered (C : Config m) (A : Derived.Actors P bits m q) : Derived.Actors P bits m q :=
  fun z t ↦ screen (C z) (A z t)

def original (C : Config m) (A : Actors P bits m) : Actors P bits m :=
  fun z ↦ screen (C z) (A z)

theorem filtered_scored (C : Config m) (A : Derived.Actors P bits m q) :
    Scored (preset C) hh K e S f (filtered C A) := by
  intro z k _
  exact ae_of_all _ fun _ _ ↦ screen_scored _ _ _ _ _ _ _

end Renew
end Proofs.BeeKEM.Security.Live.Phase
