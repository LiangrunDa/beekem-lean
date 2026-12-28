module

public import Proofs.BeeKEM.Security.SelectLevelsLateKeysBound

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys

open MeasureTheory IdealSecret SingleChallenge
open scoped ENNReal

variable {P : Suite} {n m q h : Nat}

open Cost (Tick)
open Wide.Select.Meter (Actor)
open Agreement
open Phase.Private.Single
variable {U σ Ω : Type} [DecidableEq U] {d j k u v : Nat}

open Family.Paths
open Wide.Select.Common.Pack

theorem Match.read {r t : Request U} {a b : Observe.State U} (eq : Match a b) (h : Step r t) :
    Match (Observe.step a r).value (Observe.step b t).value := by
  rcases h with rfl|⟨x,d,rfl,rfl⟩
  · exact eq.same_step _
  have hl := eq.add
  have ht := eq.update
  unfold Scan.joins at hl
  unfold Scan.updates at ht
  refine ⟨eq.shadow,?_,?_⟩
  · simp only [Observe.step_log,Scan.joins,List.filterMap_append,hl]
    rfl
  · simp only [Observe.step_log,Scan.updates,List.filterMap_append,ht]
    rfl

theorem Match.permit {a b : Observe.State (User m)} (eq : Match a b)
    (i : Slot q) (k : Nat) (x : User m) :
    (allow k i a x).value = true ↔ (allow k i b x).value = true := by
  rw [LateKeys.permit,LateKeys.permit,unchanged_count,unchanged_count,eq.count,view,view,eq.shadow]

theorem check_path {a b : Strategy (User m) (Response (User m) P n)}
    {s t : Observe.State (User m)} {i : Slot q}
    (r : From a b) (eq : Match s t) (ok : Checks (allow k i) s a) :
    Checks (allow k i) t b := by
  induction r generalizing s t with
  | stop => trivial
  | ask same pick _ ih =>
    rw [Checks] at ok ⊢
    refine ⟨?_,fun y ↦ ih y (eq.read same) (ok.2 _)⟩
    rcases same with rfl|⟨x,d,rfl,rfl⟩
    · exact fun x h ↦ (eq.permit _ _ _).mp (ok.1 x h)
    exact fun _ h ↦ nomatch h

theorem Complies.paths {A B : Player (User m) P n} {i : Slot q}
    (sub : ∀ y, From (A y) (B y)) (ok : Complies (allow k i) A) :
    Complies (allow k i) B := fun y ↦ check_path (sub y) ⟨rfl,rfl,rfl⟩ (ok y)

theorem Ceiling.paths {A B : Player U P n} {c : Nat}
    (sub : ∀ y, From (A y) (B y)) (ok : Ceiling c A) :
    Ceiling c B := fun y ↦ Bound.paths (sub y) (ok y)

end Proofs.BeeKEM.Security.Live.Wide.Select.Levels.LateKeys
