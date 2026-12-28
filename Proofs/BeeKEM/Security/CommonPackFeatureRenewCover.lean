module

public import Proofs.BeeKEM.Security.CommonPackFeatureRenewCost

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Recovery

open Phase

section Fixed

variable {α : Type} {m q B k : Nat}

def witness (q : Nat) (pol : Fin B → Renew.Policy m) : Online m q B :=
  Feature.encode (width m q) (fun _ _ ↦ true) (fun i ↦ select (pol i))

theorem witness_eq (pol : Fin B → Renew.Policy m) (i : Fin B) (t : Transcript (User m))
    (len : t.log.length ≤ q+1) :
    (((witness q pol).planWith (feature m q).cut).selected i t) =
      (((Renew.program (pol i) q).planWith throughRow).selected 0 t) := by
  refine congrArg₂ Mask.mk rfl ?_
  funext s
  change (witness q pol).read i s (key m ((feature m q).get s (throughRow s t.log))) =
    Renew.read (pol i) s (throughRow s t.log)
  rw [witness,encode_row]
  exact select_eq (pol i) s ((through_length s t.log).trans len)

theorem compatible (trace : α → Transcript (User m)) (group : α → Fin B) (use : Access m)
    (pol : Fin B → Renew.Policy m) (len : ∀ a, (trace a).log.length ≤ q+1)
    (serial : ∀ a, Serial 1 (trace a).log)
    (actual : ∀ a, Timing.Actual (trace a).dag (trace a).log)
    (safe : ∀ a, BeePred (trace a).dag k (trace a).log)
    (policy : ∀ a, Renew.Trace (pol (group a)) (trace a).dag (trace a).log) :
    ((feature m q).data trace group use).LocalChecks k := by
  refine Labeling.compatible_iff.mp ⟨witness q pol,fun a ↦ ?_⟩
  change ValidMask use k (trace a)
    (((witness q pol).planWith (feature m q).cut).selected (group a) (trace a))
  rw [witness_eq pol _ _ (len a)]
  exact (policy a).valid (serial a) (actual a) (safe a)

end Fixed

open MeasureTheory IdealSecret SingleChallenge Batch.Path

variable {P : Nat → Suite} {bits m q h B : Nat → Nat}
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)
    (pos : ∀ z, 0 < B z) (group : ∀ z k, Labeling.Scored hh K e f A z k → Fin (B z))

def family : Feature.Family (Labeling.Scored hh K e f A) m q B (fun z ↦ width (m z) (q z)) where
  pos := pos
  trace _ _ t := t.val
  group := group
  get z _ := feature (m z) (q z)
  use z _ := all (m z)

variable (R : (family hh K e f A pos group).jobs.Samples)

theorem checked (limit : ∀ z x, Game.QueryBound (A z x) (q z+1))
    (pol : ∀ z, Nat → Fin (B z) → Renew.Policy (m z))
    (policy : ∀ z k, 1 ≤ k → ∀ t : Labeling.Scored hh K e f A z k,
      Renew.Trace (pol z k (group z k t)) t.val.dag t.val.log) : R.Checked := by
  rw [R.checked_iff_local]
  intro z k hk
  refine compatible (q := q z) (fun t : Labeling.Scored hh K e f A z k ↦ t.val)
    (group z k) (all (m z)) (pol z k) ?_ ?_ ?_ ?_ (policy z k hk)
  · rintro ⟨_,x,y,_,rfl,_⟩
    exact (limit z (Derived.tags x)).length
      (((generate _ _ _ (hh z) (K z) (e z)).derived (f z)).game) k (fun _ ↦ false) (x,y)
  · rintro ⟨_,x,y,_,rfl,_⟩
    exact serial_derived (generate _ _ _ (hh z) (K z) (e z)) (f z) (A z (Derived.tags x))
      k (fun _ ↦ false) (x,y)
  · rintro ⟨_,x,y,_,rfl,_⟩
    exact Timing.actual_derived (generate _ _ _ (hh z) (K z) (e z)) k (x,y) (fun _ ↦ false)
      (A z (Derived.tags x)) (f z)
  rintro ⟨_,_,_,_,_,accept⟩
  exact accept.1

def bundle : Meter.Bundle ((family hh K e f A pos group).schedule R) :=
  (family hh K e f A pos group).bundle R (fun z _ ↦ program (m z) (q z))
    (Compile.unrestrictedReaders m)

theorem cheap (pq : PolyBound q) : (bundle hh K e f A pos group R).Cheap :=
  (family hh K e f A pos group).cheap R pq
    ⟨_,price_poly pq,fun z _ _ ↦ within (m z) (q z)⟩
    ⟨_,PolyBound.const 1,Compile.read_all m⟩

theorem reads :
    ((family hh K e f A pos group).schedule R).Reads A :=
  Online.Schedule.reads_all _ (fun _ _ ↦ rfl) A

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

theorem covered (valid : Dual.Consistent K S) (ok : R.Checked) :
    ((family hh K e f A pos group).schedule R).Covered hh K e S f A :=
  (family hh K e f A pos group).covered R hh K e f A S ok valid
    (Labeling.contains_scored hh K e f A _ (fun _ _ _ ↦ rfl))

end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Recovery
