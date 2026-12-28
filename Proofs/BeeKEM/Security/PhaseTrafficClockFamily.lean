module

public import Proofs.BeeKEM.Security.PhaseTrafficClockProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Serial throughRow)
open Learning.BatchFit.Prune
open Learning.HeldOut (Trace)
open Cost (Tick ViewBound)
open ScanRows.Intervals.Breaks (Truth)

open Learning.Joint (outputs)
open Filtered.Selective (Tiny)
open Phase.Auto (Cuts)
open Oracle.RandomBits (SameTraining)

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

variable {r z k : Nat}

def At (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (z k : Nat) (H : Fin (r+2) → Sketch (m z))
    (x : Draw (P z) (m z) (q z) (h z)) : Prop :=
  ∀ y, let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
       Covers H (q z) k (Public.visible
        ((D.derived (f z)).game.run (A z (Derived.tags x)) k (fun _ ↦ false) (x,y)))

theorem regular (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (tiny : Tiny (J z)) {H : Fin (r+2) → Sketch (m z)}
    {x : Draw (P z) (m z) (q z) (h z)} (ok : At hh K e f A z k H x)
    (u : Learning.Seeds bits q N z) (y : Nat → Bits (bits z)) (b : Bool) :
    let v := outputs J hh K e f A z k u (x,y) b
    Game.Accept k true v → Filtered.possible (q z) k v = true →
      ∃ a, Regular (H a) (q z) v := by
  intro v win yes
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let B := A z (Derived.tags x)
  let input := ticket (bits z) (N z) (q z+1) u
  let j := input.1
  let p := truncate (((J z).ord j).trans ((J z).le j)) input.2
  have cap := game_capture D (f z) B k p b ((J z).ord j) (x,y)
  let w := switch (boundary ((J z).left j) ((J z).right j) b)
  obtain ⟨a,eq⟩ := Residual.realized D (f z) (fun _ ↦ B) k x (attach p (x,y)).2 w
  have good : Covers H (q z) k (Public.visible ((D.derived (f z)).game.run B k
    (fun _ ↦ false) (x,a))) := ok a
  rw [← eq] at good
  obtain ⟨i,fit⟩ := good.projected cap (tiny j) win yes
  exact ⟨i,Truth.derived D (f z) (stage (J z) k u B) k (fun _ ↦ b) (x,y),
    Cap.outputs_length lim J hh K e f z k u (x,y) b,alone cap (tiny j),fit⟩

def Scope (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (r : Nat) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ H : Fin (r+2) → Sketch (m z), ∀ x, At hh K e f A z k H x

theorem Scope.full (ok : Scope hh K e f A r) (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (tiny : ∀ z, Tiny (J z)) :
    Filtered.Classes.Full J hh K e f A (rules bits m q N) r := by
  intro z k hk upper u
  obtain ⟨H,good⟩ := ok z k hk upper
  refine partitions (H := H) ?_ (fun _ h ↦ h.2)
  rintro _ ⟨⟨win,⟨x,y⟩,b,rfl⟩,yes⟩
  exact regular lim (tiny z) (good x) u y b win yes

def base (bits N : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) :
    FixedCoins.Algorithms Nat bits m q N :=
  Filtered.Classes.base (programs bits m q N) pm pq (width_poly pm pq) (width_poly pm pq)
    (ready bits m N pq)

def directory (bits N : Nat → Nat) (pm : PolyBound m) (pq : PolyBound q) :=
  Filtered.Meter.wrap pm pq (base bits N pm pq)

theorem sameTraining (bits N : Nat → Nat) {J : Cuts q N} (pm : PolyBound m) (pq : PolyBound q) (i d : Nat) :
    SameTraining (directory bits N pm pq i d).plan J P h :=
  Filtered.Classes.sameTraining (programs bits m q N) pm pq (width_poly pm pq) (width_poly pm pq)
    (ready bits m N pq) i d

open MeasureTheory
open Lottery.Retry (mean_const)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

def Almost (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (r : Nat) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ H : Fin (r+2) → Sketch (m z),
    ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), At hh K e f A z k H x

theorem Scope.almost (ok : Scope hh K e f A r) : Almost hh K e S f A r := by
  intro z k hk upper
  obtain ⟨H,h⟩ := ok z k hk upper
  exact ⟨H,ae_of_all _ h⟩

theorem Almost.support (ok : Almost hh K e S f A r)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) (tiny : ∀ z, Tiny (J z)) :
    Filtered.Classes.Supported J hh K e S f A (rules bits m q N) r (fun _ _ ↦ 0) := by
  intro z k hk upper
  obtain ⟨H,valid⟩ := ok z k hk upper
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let pool := {t | (∃ i, Regular (H i) (q z) t) ∧ Filtered.possible (q z) k t = true}
    refine ⟨pool,partitions (H := H) (fun _ mem ↦ mem.1) (fun _ mem ↦ mem.2),le_of_eq ?_⟩
    let μ := draws (S z) (m z) (q z) (h z)
    let ν := law μ (uniform (bits z))
    have first : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
    rw [measureReal_def]
    refine (congrArg ENNReal.toReal (measure_eq_zero_iff_ae_notMem.mpr ?_)).trans
      ENNReal.toReal_zero
    refine (first.quasiMeasurePreserving.ae valid).mono ?_
    rintro ⟨x,y⟩ good miss
    exact miss (fun b win yes ↦ ⟨regular lim (tiny z) good u y b win yes,yes⟩)
  · rw [mean_const ((J z).nonempty (bits z))]

theorem adequate (pm : PolyBound m) (pq : PolyBound q)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (tiny : ∀ z, Tiny (J z)) (ok : Almost hh K e S f A r) :
    Filtered.Adequate (base bits N pm pq) J hh K e S f A :=
  Filtered.Classes.adequate (programs bits m q N) pm pq (width_poly pm pq) (width_poly pm pq)
    (ready bits m N pq) lim Learning.Teach.no_exceptions (ok.support lim tiny)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows
