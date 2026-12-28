module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingRoster

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Roster

open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open SingleChallenge
open HeldOut (Trace)
open Polar.Stagger (Local Routes field fields programs)
open LocalCycles (Row Reached base history)
open Phase.Auto (Cuts)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)
open Varying (height)
open Oracle
open Wide.Select.Meter (Actor)
open Polar.Stagger (Dispatch States RawFits FlexFits rawPlayer flexPlayer)

section

variable {U Ω S R σ : Type}

theorem extend (G : Game U Ω S R) (C : Actor U R σ) (k : Nat) (ω : Ω)
    (w : Nat → Bool) (q d : Nat) (le : q ≤ d) (j : Nat) (s : S) (x : σ)
    (win : (G.execute k ω w j s (C.compile q x)).guess = true) :
    G.execute k ω w j s (C.compile q x) = G.execute k ω w j s (C.compile d x) := by
  induction q generalizing d j s x with
  | zero =>
    cases d with
    | zero => rfl
    | succ d =>
      cases h : (C.move x).value <;> simp [Actor.compile,h,Actor.final,Game.execute] at win ⊢
  | succ q ih =>
    obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    simp only [Actor.compile] at win ⊢
    cases h : (C.move x).value with
    | inl => rfl
    | inr r =>
      simp only [h,Game.execute] at win ⊢
      congr 1
      exact ih d (Nat.le_of_succ_le_succ le) _ _ _ win

end

section

variable {Ω S : Type} {P : Suite} {m n : Nat}

theorem completed (C : Dispatch P n m) (G : Game (User m) Ω S (Live.Wave.Response (User m) P n))
    (k : Nat) (w : Nat → Bool) (ω : Ω) (q : Nat)
    (win : (G.run (C.machine.player q) k w ω).guess = true) :
    G.run (C.machine.player q) k w ω = G.run C.player k w ω := by
  let a := G.init k ω
  let t := (C.issue a.2).value
  let b := (t.machine.boot a.2).value
  change (G.execute k ω w 0 a.1 (C.machine.compile q (t,b))).guess = true at win
  change G.execute k ω w 0 a.1 (C.machine.compile q (t,b)) = G.execute k ω w 0 a.1 (t.player a.2)
  rw [C.agree] at win ⊢
  rw [← t.machine_player (q := q + t.budget) (Nat.le_add_left _ _)]
  exact extend G t.machine k ω w _ _ (Nat.le_add_right _ _) 0 a.1 b win

theorem scored_machine (C : Dispatch P n m) (D : Data (User m) Ω P n) (f : Transform Ω n)
    (k : Nat) (w : Nat → Bool) (ω : Coins Ω (Bits n)) (d q : Nat)
    (win : Game.Accept k true ((D.derived f).game.run (C.machine.player d) k w ω)) :
    Scored q k ((D.derived f).game.run (C.machine.player d) k w ω) := by
  have eq := completed C _ _ _ _ _ win.2
  rw [eq] at win ⊢
  exact scored C.routes D f k w ω win

end

variable {P : Nat → Suite} {bits m q h N u : Nat → Nat} {J : Cuts q N}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}

def rawPolicy (A : Setup P bits) (m : Nat → Nat) : RawPolicy P bits m (States P bits m) where
  unit := fun _ ↦ 1
  poly := PolyBound.const 1
  base a b c := a = A.e ∧ b = A.fill ∧ c = A.pad
  player X := ∀ z, ∃ C : Dispatch (P z) (bits z) (m z), X z = C.machine

def flexPolicy (A : Setup P bits) (m q : Nat → Nat) :
    FlexPolicy P bits m q (States P bits m) where
  unit := fun _ ↦ 1
  poly := PolyBound.const 1
  base a b c := a = A.enc ∧ b = A.fill ∧ c = A.pad
  player X := ∀ z t, ∃ C : Dispatch (P z) (bits z) (m z), (X z t).value = C.machine

theorem raw_allowed (A : Setup P bits) {C : Polar.Stagger.Raw P bits m}
    (pq : PolyBound q) (pu : PolyBound u) (ok : RawFits C q u) :
    RawPolicy.Allowed (rawPolicy A m) q (Polar.Stagger.original C) :=
  ok.permitted pq pu (fun z ↦ ⟨C z,rfl⟩)

theorem flex_allowed (A : Setup P bits) {C : Polar.Stagger.Flex P bits m q}
    (pq : PolyBound q) (pu : PolyBound u) (ok : FlexFits C u) :
    FlexPolicy.Allowed (flexPolicy A m q) (Polar.Stagger.tagged C) :=
  ok.permitted pq pu (fun z t ↦ ⟨(C z t).value,rfl⟩)

theorem raw_class (A : Setup P bits) {C : Polar.Stagger.Raw P bits m}
    (pq : PolyBound q) (pu : PolyBound u) (ok : RawFits C q u) :
    RawClass (rawPolicy A m) q (rawPlayer C) :=
  ⟨_,raw_allowed A pq pu ok,ok.value⟩

theorem flex_class (A : Setup P bits) {C : Polar.Stagger.Flex P bits m q}
    (pq : PolyBound q) (pu : PolyBound u) (ok : FlexFits C u) :
    FlexClass (flexPolicy A m q) (flexPlayer C) :=
  ⟨_,flex_allowed A pq pu ok,ok.value⟩

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {M : Nat} {A : Setup P bits} {S : ∀ z, Sources (P z) Unit}
    {f : ∀ z, Transform (Draw (P z) M (q z) (h z)) (bits z)}

theorem raw_scope (X : Actors P bits (fun _ ↦ M))
    (ok : RawClass (rawPolicy A (fun _ ↦ M)) q X) :
    FixedCoins.Bounded J hh K e S f (fun z _ ↦ X z)
      (fields bits (fun _ ↦ M) q N) := by
  obtain ⟨C,allowed,rfl⟩ := ok
  refine ⟨M-2,_,Teach.no_exceptions,Full.supported (full_of_scored ?_ (fun _ ↦ by omega))⟩
  intro z k _ tag w ω D t
  obtain ⟨Y,eq⟩ := allowed.1 z
  change Game.Accept k true ((D.derived (f z)).game.run ((C z).player (q z+1)) k w ω) →
    Scored (q z) k ((D.derived (f z)).game.run ((C z).player (q z+1)) k w ω)
  rw [eq]
  exact scored_machine Y D (f z) k w ω _ _

theorem flex_scope (X : Derived.Actors P bits (fun _ ↦ M) q)
    (ok : FlexClass (flexPolicy A (fun _ ↦ M) q) X) :
    FixedCoins.Bounded J hh K e S f X (fields bits (fun _ ↦ M) q N) := by
  obtain ⟨C,allowed,rfl⟩ := ok
  refine ⟨M-2,_,Teach.no_exceptions,Full.supported (full_of_scored ?_ (fun _ ↦ by omega))⟩
  intro z k _ tag w ω D t
  obtain ⟨Y,eq⟩ := allowed.1 z tag
  change Game.Accept k true
    ((D.derived (f z)).game.run ((C z tag).value.player (q z+1)) k w ω) →
    Scored (q z) k ((D.derived (f z)).game.run ((C z tag).value.player (q z+1)) k w ω)
  rw [eq]
  exact scored_machine Y D (f z) k w ω _ _

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Roster
