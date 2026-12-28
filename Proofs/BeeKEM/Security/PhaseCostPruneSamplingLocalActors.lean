module

public import Proofs.BeeKEM.Security.PhaseCostPruneSamplingLocalRoutes

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home

open IdealSecret Wide Wide.Select Wide.Select.Common Batch.Path
open SingleChallenge
open Pack (Feature Online throughRow)
open HeldOut (Trace)
open Phase.Auto (Cuts)
open Cost (Tick)
open Pack.Feature.Recovery (feature)
open Wide.Select.Meter (Actor)
open Polar.Stagger (Dispatch)
open Lottery (RawPolicy FlexPolicy)
open Lottery.Audit (RawClass FlexClass)

variable {P : Nat → Suite} {bits m q h N : Nat → Nat}
    {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {X : Derived.Actors P bits m q}

def Approved (X : Derived.Actors P bits m q) : Prop :=
  ∃ r, ∀ z k, 1 ≤ k → ∃ R : Menu (m z) (r+2), ∀ t, Allows R k (X z t)

theorem of_forms {r : Nat}
    (forms : ∀ z k : Nat, 1 ≤ k → ∃ R : Menu (m z) (r+2),
      ∀ t, ∃ F : Pack.Syntax.Form (User (m z)), F.Allows (X z t) ∧ verify R k F = true) :
    Approved X := by
  refine ⟨r,fun z k hk ↦ ?_⟩
  obtain ⟨R,ok⟩ := forms z k hk
  refine ⟨R,fun t ↦ ?_⟩
  obtain ⟨_,shape,pass⟩ := ok t
  exact approve pass shape

theorem Approved.local (ok : Approved X) : Local hh K e f X := by
  obtain ⟨r,ok⟩ := ok
  refine ⟨r,fun z k hk ↦ ?_⟩
  obtain ⟨R,permit⟩ := ok z k hk
  refine ⟨R,?_⟩
  rintro t ⟨win,ω,b,rfl⟩
  exact (permit (Derived.tags ω.1)).trace
    (generate _ _ _ (hh z) (K z) (e z)) (f z) (fun _ ↦ b) ω win.1

theorem of_follows (ok : ∀ z k : Nat, 1 ≤ k → ∃ R : Renew.Policy (m z),
    ∀ tags, Renew.BranchRule.Allowed R (X z tags)) : Local hh K e f X := by
  refine ⟨0,fun z k hk ↦ ?_⟩
  obtain ⟨R,permit⟩ := ok z k hk
  refine ⟨fun _ _ ↦ R,?_⟩
  rintro t ⟨_,ω,b,rfl⟩
  exact ⟨0,(permit (Derived.tags ω.1)).trace
    (generate _ _ _ (hh z) (K z) (e z)) (f z) k (fun _ ↦ b) ω⟩

def cycleMenu (m : Nat) : Menu m 2 :=
  fun i _ ↦ LocalCycles.policy m (i.val-1+4)

theorem of_scored {m q k : Nat} {t : Trace m} (ok : Roster.Scored q k t)
    (len : t.log.length ≤ q+1) : Meets (cycleMenu m) q k t := by
  have room : addCount t.log ≤ m := by
    have h := ok.small
    unfold Roster.bucket at h
    omega
  have eq : (grade t).val-1 = Roster.bucket t := by
    simp only [grade,Nat.min_eq_left room,Roster.bucket]
  apply Meets.of_valid (a := 0) len
  rw [cycleMenu,eq]
  exact ok.localAt

theorem of_dispatch (cfg : ∀ z tags,
    ∃ C : Dispatch (P z) (bits z) (m z), X z tags = C.machine.player (q z+1)) :
    Split hh K e f X := by
  refine ⟨0,fun z k _ ↦ buckets (cycleMenu (m z)) ?_⟩
  rintro t ⟨win,ω,b,rfl⟩
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  obtain ⟨C,eq⟩ := cfg z (Derived.tags ω.1)
  simp only [Joint.run,eq] at win ⊢
  exact of_scored (Roster.scored_machine C D (f z) k (fun _ ↦ b) ω _ _ win).visible
    ((C.machine.queryBound _).length _ _ _ _)

theorem raw_dispatch {A : Setup P bits} {Y : Actors P bits m}
    (ok : RawClass (Roster.rawPolicy A m) q Y) :
    Split hh K e f (fun z _ ↦ Y z) := by
  obtain ⟨C,hc,rfl⟩ := ok
  apply of_dispatch
  intro z _
  obtain ⟨p,same⟩ := hc.1 z
  exact ⟨p,congrArg (fun a ↦ Actor.player a (q z+1)) same⟩

theorem flex_dispatch {A : Setup P bits}
    (ok : FlexClass (Roster.flexPolicy A m q) X) : Split hh K e f X := by
  obtain ⟨C,hc,rfl⟩ := ok
  apply of_dispatch
  intro z tag
  obtain ⟨p,same⟩ := hc.1 z tag
  exact ⟨p,congrArg (fun a ↦ Actor.player a (q z+1)) same⟩

variable {σ : Nat → Type}

def rawPolicy (A : Setup P bits) (m q : Nat → Nat) (σ : Nat → Type) :
    RawPolicy P bits m σ where
  unit := fun _ ↦ 1
  poly := PolyBound.const 1
  base a b c := a = A.e ∧ b = A.fill ∧ c = A.pad
  player Y := Approved (q := q) (fun z _ ↦ Actor.originals q Y z)

def flexPolicy (A : Setup P bits) (m q : Nat → Nat) (σ : Nat → Type) :
    FlexPolicy P bits m q σ where
  unit := fun _ ↦ 1
  poly := PolyBound.const 1
  base a b c := a = A.enc ∧ b = A.fill ∧ c = A.pad
  player Y := Approved (Actor.tagged Y)

theorem raw_approved {A : Setup P bits} {Y : Actors P bits m}
    (ok : RawClass (rawPolicy A m q σ) q Y) : Split hh K e f (fun z _ ↦ Y z) := by
  obtain ⟨C,hc,rfl⟩ := ok
  have valid : Approved (q := q) (fun z _ ↦ Actor.originals q C z) := hc.1
  exact valid.local.split (fun z _ ↦ Actor.originals_limit q C z)

theorem flex_approved {A : Setup P bits}
    (ok : FlexClass (flexPolicy A m q σ) X) : Split hh K e f X := by
  obtain ⟨C,hc,rfl⟩ := ok
  have valid : Approved (Actor.tagged C) := hc.1
  exact valid.local.split (Actor.tagged_limit C)

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Prune.Sampling.Home
