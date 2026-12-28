module

public import Proofs.BeeKEM.Security.PhaseCostManyExact
public import Proofs.BeeKEM.Security.PhaseLearningManyExactFamily
public import Proofs.BeeKEM.Security.PhaseCostManyMain

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Exact.Meter

open Many.Meter (Program Ready)
open IdealSecret Wide Wide.Select Wide.Select.Common MeasureTheory Batch.Path
open Phase.Auto (Cuts)
open Grouped.Meter (Schedules Timely)
open Wide.Select.Meter (Actor)
open Wide.Select.Meter.Actor (DerivedCode originals)
open Learning.Meter (Primitive)
open scoped ENNReal
open Lottery (RawPolicy FlexPolicy)
open Residual (Amount magnitude)

section Program

variable {m q W p : Nat} {R : Rule m q W} (D : Program R) (r u : Nat) (pos : 0 < u)

def algorithm : BatchFit.Meter.Code (plan R r u pos) where
  field := D.field
  label k n Y := solve r u pos (D.run k n Y)
  correct k n Y := solve_eq r u pos _ (D.correct k n Y)

def bound (r u n p : Nat) := p+(1+price r u n p)

theorem algorithm_within (k n : Nat) (fast : D.Within k n p) :
    (algorithm D r u pos).Within k n (bound r u n p) where
  field s xs l v := (fast.field s xs l v).trans (Nat.le_add_right _ _)
  label Y len := (solve_steps r u pos _ (fast.run Y len)).trans
    ((Nat.le_add_left _ 1).trans (Nat.le_add_left _ _))

theorem bound_poly (r : Nat) {u n p : Nat → Nat} (pu : PolyBound u)
    (pn : PolyBound n) (pp : PolyBound p) :
    PolyBound (fun z ↦ bound r (u z) (n z) (p z)) :=
  pp.add ((PolyBound.const 1).add (price_poly r pu pn pp))

end Program

section Plans

variable {bits m q N W : Nat → Nat} {R : Rules bits m q N W}

def codes (V : Many.Meter.Programs R) (r d : Nat) : BatchFit.Meter.Codes (plans R r d) :=
  fun z k a ↦
    let D := V z k a
    ⟨algorithm D.value r _ (limit_pos m q W (r+1) d z),D.steps+1⟩

theorem fast (V : Many.Meter.Programs R) (pm : PolyBound m) (pq : PolyBound q)
    (pW : PolyBound W) (ready : Ready V) (r d : Nat) :
    BatchFit.Meter.Fast (codes V r d) := by
  intro t pt
  obtain ⟨p,pp,feature⟩ := ready t pt
  refine ⟨_,bound_poly r (limit_poly pm pq pW (r+1) d) pt pp,?_⟩
  intro z k hk a
  obtain ⟨read,charged⟩ := feature z k hk a
  exact ⟨Nat.add_le_add read (Nat.le_add_right _ _),
    algorithm_within _ r _ (limit_pos m q W (r+1) d z) k (t z) charged⟩

end Plans

variable {P : Nat → Suite} {σ : Nat → Type} {bits m q h N W : Nat → Nat}
    {R : Rules bits m q N W} {J : Cuts q N}
    [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {K : ∀ z, Keys (P z)} {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {S : ∀ z, Sources (P z) Unit}

variable {D : Schedules J} {V : Many.Meter.Programs R} {T : Primitive P} {r : Nat}
    {hh : ∀ z, 0 < h z} {fill : ∀ z, (P z).SK} {pad : ∀ z, Bits (bits z)}
    {len : ∀ z, (P z).SK → Nat} {enc : ∀ z, (P z).DK → Bits (bits z)}
    {decode : ∀ z, Bits (bits z) → (P z).SK}
    (v : Dual.Consistent K S)
    (pb : PolyBound bits) (pm : PolyBound m) (pq : PolyBound q) (ph : PolyBound h)
    (pn : PolyBound N) (pW : PolyBound W)
    {ε : Nat → ℝ≥0∞} {err : Amount} (fixed : Dual.Fixed S ε) (small : Negligible ε)
    (room : ∀ z, Nat.clog 2 (q z+2) < h z)
    (tape : T.Fast) (law : T.Law S) (load : Timely D) (ready : Ready V)
    (rare : UniformSmall (magnitude err))

variable [∀ z, Countable (P z).PK] [∀ z, Countable (P z).SK]
    [∀ z, Countable (P z).DK] [∀ z, Countable (P z).Coins]
    [∀ z, MeasurableSingletonClass (P z).PK] [∀ z, MeasurableSingletonClass (P z).SK]
    [∀ z, MeasurableSingletonClass (P z).DK] [∀ z, MeasurableSingletonClass (P z).Coins]

include fixed small v pb pm pq ph pn pW room tape law load ready rare

theorem raw_main {Z : RawPolicy P bits m σ} {A : Actor.Original P bits m σ}
    (G : ∀ d, Nonempty (Randomize.Meter.RawGames h
      (BatchFit.Meter.Raw D (codes V r d) T S e h Z d) Z false S len e))
    (base : Z.base e fill pad) (actor : RawPolicy.Allowed Z q A)
    (ok : Supported J hh K e S (fun _ ↦ Data.unchanged)
      (fun z _ ↦ originals q A z) R (r+1) err) :
    UniformSmall (Wide.advantage m q h hh K e S (originals q A)) ∧
      Wide.Reliable m q h hh K e S (originals q A) ∧
      UniformSmall (Growth.rawExcess m q h hh K e S (originals q A)) := by
  apply BatchFit.Meter.raw_diagonal (len := len) v pb pm pq ph pn fixed small
    room tape law load base actor
  exact fun d ↦ ⟨_,W,plans R r d,codes V r d,err,groups_poly pm pq pW r d,pW,
    fast V pm pq pW ready r d,rare,attains ok d,G d⟩

theorem flex_main {Z : FlexPolicy P bits m q σ} {A : DerivedCode P bits m q σ}
    (parse : ∀ z, Function.LeftInverse (decode z) (e z))
    (G : ∀ d, Nonempty (Randomize.Meter.FlexGames h
      (BatchFit.Meter.Flex D (codes V r d) T S e h Z enc d) Z false S len e enc))
    (base : Z.base enc fill pad) (actor : FlexPolicy.Allowed Z A)
    (ok : Supported J hh K e S (fun z ↦ Derived.transform (enc z) (decode z))
      (Actor.tagged A) R (r+1) err) :
    UniformSmall (Derived.advantage m q h hh K e S (Actor.tagged A) enc decode) ∧
      Derived.Reliable m q h hh K e S (Actor.tagged A) enc decode ∧
      UniformSmall (Growth.flexExcess m q h hh K e S (Actor.tagged A) enc decode) := by
  apply BatchFit.Meter.flex_diagonal (len := len) v pb pm pq ph pn fixed small
    room tape law load parse base actor
  exact fun d ↦ ⟨_,W,plans R r d,codes V r d,err,groups_poly pm pq pW r d,pW,
    fast V pm pq pW ready r d,rare,attains ok d,G d⟩

end Proofs.BeeKEM.Security.Live.Phase.Learning.BatchFit.Many.Exact.Meter
