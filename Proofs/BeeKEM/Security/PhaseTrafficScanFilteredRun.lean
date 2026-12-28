module

public import Proofs.BeeKEM.Security.PhaseTrafficScanFilteredSingle

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows

open Wide Wide.Select Wide.Select.Common
open IdealSecret SingleChallenge Batch.Path
open Pack (Feature Online Serial throughRow)
open Pack.Labeling (Site Limits Palette permitted_initial permitted_row)
open Learning.BatchFit.Prune
open Learning.Joint.Meter.Color (Lookup Program)
open Pack.Meter (Routine)
open Cost (Tick ViewBound)

namespace Intervals
open Timing
open Frontier (users)
open Bands.Mirror (minimum)
open Oracle.RandomBits (SameTraining)
open Learning.Joint (outputs)
open Phase.Auto (Cuts)

variable {P : Nat → Suite} {bits m q N h : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

open Filtered.Selective (Tiny)
variable {r : Nat}

def Focused (q k r : Nat) {m : Nat} (t : Transcript (User m)) : Prop :=
  Game.Accept k true t → ∀ i : Wide.Slot q, Common.Targets (Common.all m) t.log i → Short r k t i

def At (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (r z k : Nat)
    (x : Draw (P z) (m z) (q z) (h z)) : Prop :=
  ∀ y, let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
       Focused (q z) k r (Public.visible ((D.derived (f z)).game.run
         (A z (Derived.tags x)) k (fun _ ↦ false) (x,y)))

theorem remaining {z k : Nat} (tiny : Tiny (J z))
    {x : Draw (P z) (m z) (q z) (h z)} (ok : At hh K e f A r z k x)
    (u : Learning.Seeds bits q N z) (y : Nat → Bits (bits z)) (b : Bool) :
    let v := outputs J hh K e f A z k u (x,y) b
    Game.Accept k true v → Filtered.possible (q z) k v = true → Remaining r (q z) k v := by
  intro v win yes
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let B := A z (Derived.tags x)
  let input := ticket (bits z) (N z) (q z+1) u
  let j := input.1
  let p := truncate (((J z).ord j).trans ((J z).le j)) input.2
  have cap := game_capture D (f z) B k p b ((J z).ord j) (x,y)
  let w := switch (boundary ((J z).left j) ((J z).right j) b)
  obtain ⟨a,eq⟩ := Residual.realized D (f z) (fun _ ↦ B) k x (attach p (x,y)).2 w
  have good : Focused (q z) k r (Public.visible ((D.derived (f z)).game.run B k
    (fun _ ↦ false) (x,a))) := ok a
  rw [← eq] at good
  exact single cap (tiny j) yes (fun i h ↦ good (cap.score.mp win) i h.original)

def Scope (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (r : Nat) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ x, At hh K e f A r z k x

theorem Scope.small (ok : Scope hh K e f A r) (tiny : ∀ z, Tiny (J z)) :
    Small J hh K e f A r := by
  intro z k hk upper u
  rintro _ ⟨⟨win,⟨x,y⟩,b,rfl⟩,yes⟩
  exact remaining (tiny z) (ok z k hk upper x) u y b win yes

open MeasureTheory
open Lottery.Retry (mean_const)
open Residual (Amount magnitude)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
variable {S : ∀ z, Sources (P z) Unit}

def Almost (hh : ∀ z, 0 < h z) (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (r : Nat) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), At hh K e f A r z k x

theorem Scope.almost (ok : Scope hh K e f A r) : Almost hh K e S f A r :=
  fun z k hk upper ↦ ae_of_all _ (ok z k hk upper)

theorem Almost.support (ok : Almost hh K e S f A r) (tiny : ∀ z, Tiny (J z)) :
    Filtered.Classes.Supported J hh K e S f A ((tables m q r).rules bits N) 0
      (fun _ _ ↦ 0) := by
  intro z k hk upper
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let T := tables m q r
    let pool := {t | ∃ j, Between (T.field z k) k (T.rows z k) j t}
    refine ⟨pool,buckets _ (fun _ mem ↦ mem),le_of_eq ?_⟩
    let μ := draws (S z) (m z) (q z) (h z)
    let ν := law μ (uniform (bits z))
    have first : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
    rw [measureReal_def]
    refine (congrArg ENNReal.toReal (measure_eq_zero_iff_ae_notMem.mpr ?_)).trans
      ENNReal.toReal_zero
    refine (first.quasiMeasurePreserving.ae (ok z k hk upper)).mono ?_
    rintro ⟨x,y⟩ good miss
    apply miss
    intro b win yes
    let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
    let L := stage (J z) k u (A z (Derived.tags x))
    exact tested (test (real_log_derived D k (x,y) (fun _ ↦ b) L (f z)) yes
      (remaining (tiny z) good u y b win yes))
      (Pack.serial_derived D (f z) L k (fun _ ↦ b) (x,y))
  · rw [mean_const ((J z).nonempty (bits z))]

theorem single_adequate (pm : PolyBound m) (pq : PolyBound q) (r : Nat)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (tiny : ∀ z, Tiny (J z)) (ok : Almost hh K e S f A r) :
    Filtered.Adequate (base bits N pm pq r) J hh K e S f A :=
  Filtered.Classes.adequate ((tables m q r).programs bits N) pm pq (Bands.Mirror.total_poly pm pq r)
    (pm.add (PolyBound.const 2))
    ((tables m q r).ready bits N pm pq (Bands.Mirror.total_poly pm pq r) (fast r pq))
    lim Learning.Teach.no_exceptions (ok.support tiny)

end Intervals

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ScanRows
