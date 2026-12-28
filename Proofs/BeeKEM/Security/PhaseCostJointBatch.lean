module

public import Proofs.BeeKEM.Security.PhaseCostJointScreen
public import Proofs.BeeKEM.Security.PhaseCostLearningDraw

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter

open IdealSecret Wide Wide.Select Wide.Select.Common
open Wide.Select.Common.Pack.Keyed (Policy)
open Wide.Select.Common.Pack.Keyed.Meter (Routine Builder)
open Wide.Select.Common.Pack.Meter (Slicer)
open Cost (Tick ViewBound)
open Lottery (Short)
open Pack.Feature (Cell)
open HeldOut (Trace)
open Cost.Path (table_value table_steps)
open Select.Meter.Log (fillBound fill_poly testSome testSome_value testSome_steps testBound test_poly)
open Learning.Meter (TraceCode)
open Teach (Plan Plans)
open Teach.Meter (Code Codes Fast)

open MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode FlexPrice originals)
open Learning.Meter (Generator TapeCode Primitive every_valid)
open Lottery.AddressSampler (finite)
open scoped ENNReal

abbrev Logs (bits m q N w : Nat → Nat) :=
  ∀ z, Nat → Seeds bits q N z → Fin (w z) → Pair (m z)

variable {bits m q N w t : Nat → Nat} {F : Logs bits m q N w}

structure PairCode (F : Logs bits m q N w) where
  draw : ∀ z, Nat → Seeds bits q N z → Fin (w z) → Tick (Pair (m z))
  correct : ∀ z k d i, (draw z k d i).value = F z k d i

namespace PairCode

variable (V : PairCode F) (pw : ∀ z, 0 < w z)

def Fast : Prop :=
  ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d i,
    (V.draw z k d i).steps ≤ p z ∧ Sized (q z) (F z k d i)

def once (z k : Nat) (d : Seeds bits q N z) : Generator (Pair (m z)) where
  width := w z
  pos := pw z
  read := V.draw z k d

def gather (t : Nat → Nat) (z k : Nat) (d : Seeds bits q N z)
    (s : Fin (size w t z)) : Tick (Fin (t z) → Pair (m z)) :=
  ((V.once pw z k d).vector (t z)).read s

theorem gather_value (t : Nat → Nat) (z k : Nat) (d : Seeds bits q N z)
    (s : Fin (size w t z)) :
    (V.gather pw t z k d s).value = fun j ↦ F z k d (Learning.select (pw z) (t z) s.val j) := by
  let A := V.once pw z k d
  refine (A.array_value (Equiv.refl (Fin (t z))) s).trans ?_
  rw [select_eq (pw z) (show Fin (w z ^ t z) from s)]
  funext i
  exact V.correct z k d (finFunctionFinEquiv.symm s i)

theorem gather_fast (pt : PolyBound t) (ok : V.Fast) :
    ∃ p, PolyBound p ∧ ∀ z k, 1 ≤ k → ∀ d s,
      (V.gather pw t z k d s).steps ≤ p z ∧
        ∀ j, Sized (q z) ((V.gather pw t z k d s).value j) := by
  obtain ⟨p,pp,fee⟩ := ok
  refine ⟨_,Generator.array_poly pt pp,?_⟩
  intro z k hk d s
  rw [gather_value]
  refine ⟨?_,fun j ↦ (fee z k hk d _).2⟩
  exact Generator.array_steps (V.once pw z k d) (Equiv.refl (Fin (t z)))
    (fun i ↦ (fee z k hk d i).1) s

end PairCode

variable {P : Nat → Suite} {σ : Nat → Type} {h : Nat → Nat}
    {J : Cuts q N} {X : Drawers P m q h w}

variable (D : Schedules J) (hh : ∀ z, 0 < h z)
    (fill : ∀ z, (P z).SK) (g : ∀ z, MapKey (P z) (bits z))
    (pad : ∀ z, Bits (bits z)) (A : DerivedCode P bits m q σ) (V : TapeCode X)
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    (valid : ∀ z i, Valid (K z) (X z i))
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (go : ∀ z, Wide.Select.Matches (g z) (e z) (f z))

def simulate : PairCode (bits := bits) (m := m) (q := q) (N := N) (w := widthOf bits q w)
    (fun z k d i ↦ Joint.run k (generate (m z) (q z) (h z) (hh z) (K z) (e z)) (f z)
      (fun u ↦ stage (J z) k d (Actor.tagged A z u)) (sample (Q := q z+1) (X z) i)) where
  draw z k d i := trial (D z) (hh z) (fill z) (g z) (pad z) (A z) (V.draw z) k d i
  correct z k d i := by
    have legit : ∀ j, Valid (K z) (V.draw z j).value := by
      intro j
      rw [V.correct]
      exact valid z j
    refine (trial_value (D z) (hh z) (fill z) (g z) (pad z) (A z) (V.draw z) k d i
      legit (room z) (go z)).trans ?_
    simp only [V.correct]
    rfl

theorem simulate_fast (pb : PolyBound bits) (pn : Short N)
    (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (cheap : V.Fast) (actor : ∃ u, PolyBound u ∧ FlexPrice u A) (load : Timely D) :
    (simulate D hh fill g pad A V valid room go).Fast := by
  obtain ⟨p,pp,cost⟩ := cheap
  obtain ⟨u,pu,fee⟩ := actor
  obtain ⟨b,pl,tariff⟩ := load
  let T := simulate D hh fill g pad A V valid room go
  refine ⟨_,trial_poly pb pn pm pq ph pp pu pl,?_⟩
  intro z k _ d i
  exact ⟨trial_steps _ _ _ _ _ _ _ _ _ _ (cost z) (fee z) (tariff z),
    (congrArg (Sized (q z)) (T.correct z k d i)).mp
      (trial_log (D z) (hh z) (fill z) (g z) (pad z) (A z) (V.draw z) k d i)⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.Joint.Meter
