module

public import Proofs.BeeKEM.Security.CommonPackFeatureExact
public import Proofs.BeeKEM.Security.CommonPackFeatureRenewCover
public import Proofs.BeeKEM.Security.PhaseRenewCheck

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Recovery

open Phase
open MeasureTheory IdealSecret SingleChallenge Batch.Path

structure Bank (m B : Nat → Nat) where
  pos : ∀ z, 0 < B z
  policy : ∀ z, Nat → Fin (B z) → Renew.Policy (m z)

namespace Bank

variable {m q B : Nat → Nat} (R : Bank m B)

def schema (q : Nat → Nat) : Schema m q B (fun z ↦ width (m z) (q z)) :=
  ⟨R.pos,fun z _ ↦ feature (m z) (q z),fun z _ ↦ all (m z)⟩

def tables (q : Nat → Nat) : Tables m q B (fun z ↦ width (m z) (q z)) :=
  fun z k ↦ tabulate _ (witness (q z) (R.policy z k))

def schedule (q : Nat → Nat) := (R.schema q).schedule (R.tables q)

def bundle (q : Nat → Nat) : Meter.Bundle (R.schedule q) :=
  (R.schema q).bundle (R.tables q) (fun z _ ↦ program (m z) (q z))
    (Compile.unrestrictedReaders m)

theorem cheap (pq : PolyBound q) : (R.bundle q).Cheap :=
  (R.schema q).cheap (R.tables q) pq ⟨_,price_poly pq,fun z _ _ ↦ within (m z) (q z)⟩
    ⟨_,PolyBound.const 1,Compile.read_all m⟩

def check (z k : Nat) (t : Transcript (User (m z))) : Bool :=
  (List.finRange (B z)).any fun i ↦ Renew.verify (R.policy z k i) t.dag t.log

theorem check_iff (z k : Nat) (t : Transcript (User (m z))) :
    R.check z k t = true ↔ ∃ i, Renew.Trace (R.policy z k i) t.dag t.log := by
  simp only [check,List.any_eq_true,List.mem_finRange,true_and,Renew.verify_iff]

theorem qualifies (z k : Nat) (t : Transcript (User (m z)))
    (len : t.log.length ≤ q z+1) (serial : Serial 1 t.log)
    (actual : Timing.Actual t.dag t.log) (safe : BeePred t.dag k t.log)
    (hit : R.check z k t = true) : (R.schedule q).Qualifies z k t := by
  obtain ⟨i,ok⟩ := (R.check_iff z k t).mp hit
  refine ⟨i,?_⟩
  change ValidMask (all (m z)) k t ((((tabulate _ (witness (q z) (R.policy z k))).online
    (feature (m z) (q z))).planWith throughRow).selected i t)
  rw [plan_eq,witness_eq _ _ _ len]
  exact ok.valid serial actual safe

variable {P : Nat → Suite} {bits h : Nat → Nat}
    (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q)

theorem reads : (R.schedule q).Reads A := (R.schedule q).reads_all (fun _ _ ↦ rfl) A

def Accepts : Prop :=
  ∀ z k, 1 ≤ k → ∀ t : Labeling.Scored hh K e f A z k, R.check z k t.val = true

theorem qualifies_ideal (limit : ∀ z x, Game.QueryBound (A z x) (q z+1)) (z k : Nat)
    (x : Draw (P z) (m z) (q z) (h z)) (y : Nat → Bits (bits z))
    (win : Game.Accept k true (Labeling.ideal hh K e f A z k x y))
    (hit : R.check z k (Labeling.ideal hh K e f A z k x y) = true) :
    (R.schedule q).Qualifies z k (Labeling.ideal hh K e f A z k x y) := by
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let V := A z (Derived.tags x)
  let w : Nat → Bool := fun _ ↦ false
  exact R.qualifies z k _ ((limit z (Derived.tags x)).length (D.derived (f z)).game k w (x,y))
    (serial_derived D (f z) V k w (x,y))
    (Timing.actual_derived D k (x,y) w V (f z)) win.1 hit

variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    (S : ∀ z, Sources (P z) Unit)

theorem covered (limit : ∀ z x, Game.QueryBound (A z x) (q z+1)) (v : Dual.Consistent K S)
    (ok : R.Accepts hh K e f A) : (R.schedule q).Covered hh K e S f A := by
  intro z k hk
  refine (Wide.valid (S z) (m z) (q z) (h z) (v z)).mono ?_
  intro x valid y _ _ win
  exact R.qualifies_ideal hh K e f A limit z k x y win (ok z k hk ⟨_,x,y,valid,rfl,win⟩)

theorem rare (limit : ∀ z x, Game.QueryBound (A z x) (q z+1))
    (small : UniformSmall fun z k ↦ draws (S z) (m z) (q z) (h z) {x | ∃ y,
      let t := Labeling.ideal hh K e f A z k x y
      Game.Accept k true t ∧ R.check z k t = false}) :
    (R.schedule q).Rare hh K e S f A := by
  refine UniformSmall.mono small fun z k _ ↦ measure_mono ?_
  rintro x ⟨y,win,miss⟩
  exact ⟨y,win,Bool.eq_false_iff.mpr fun yes ↦
    miss (R.qualifies_ideal hh K e f A limit z k x y win yes)⟩

end Bank
end Proofs.BeeKEM.Security.Live.Wide.Select.Common.Pack.Feature.Recovery
