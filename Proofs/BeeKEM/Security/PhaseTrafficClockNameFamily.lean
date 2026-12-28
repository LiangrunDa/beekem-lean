module

public import Proofs.BeeKEM.Security.PhaseTrafficClockNameProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names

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

variable {P : Nat → Suite} {bits m q N h W : Nat → Nat}
    {J : Cuts q N} {hh : ∀ z, 0 < h z} {K : ∀ z, Keys (P z)}
    {e : ∀ z, (P z).SK ↪ Bits (bits z)}
    {f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z)}
    {A : Derived.Actors P bits m q}

variable {r z k : Nat} {F : Fields m q W}

def At (F : Fields m q W) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (z k : Nat) (H : Fin (r+2) → Diagram (m z) (W z))
    (x : Draw (P z) (m z) (q z) (h z)) : Prop :=
  ∀ y, let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
       Certified (F z k) H k (Public.visible
        ((D.derived (f z)).game.run (A z (Derived.tags x)) k (fun _ ↦ false) (x,y)))

theorem regular (stable : Stable (F z k))
    (tiny : Tiny (J z)) {H : Fin (r+2) → Diagram (m z) (W z)}
    {x : Draw (P z) (m z) (q z) (h z)} (ok : At F hh K e f A z k H x)
    (u : Learning.Seeds bits q N z) (y : Nat → Bits (bits z)) (b : Bool) :
    let v := outputs J hh K e f A z k u (x,y) b
    Game.Accept k true v → Filtered.possible (q z) k v = true →
      Suitable (F z k) H v := by
  intro v win yes
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let B := A z (Derived.tags x)
  let input := ticket (bits z) (N z) (q z+1) u
  let j := input.1
  let p := truncate (((J z).ord j).trans ((J z).le j)) input.2
  have cap := game_capture D (f z) B k p b ((J z).ord j) (x,y)
  let w := switch (boundary ((J z).left j) ((J z).right j) b)
  obtain ⟨a,eq⟩ := Residual.realized D (f z) (fun _ ↦ B) k x (attach p (x,y)).2 w
  have good : Certified (F z k) H k (Public.visible ((D.derived (f z)).game.run B k
    (fun _ ↦ false) (x,a))) := ok a
  rw [← eq] at good
  exact good.projected stable cap (tiny j) win yes

def Steady (F : Fields m q W) := ∀ z k, 1 ≤ k → Stable (F z k)

open MeasureTheory
open Lottery.Retry (mean_const)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

def Almost (F : Fields m q W) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (r : Nat) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ H : Fin (r+2) → Diagram (m z) (W z),
    ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), At F hh K e f A z k H x

theorem Almost.support (ok : Almost F hh K e S f A r)
    (stable : Steady F) (tiny : ∀ z, Tiny (J z)) :
    Filtered.Classes.Supported J hh K e S f A (rules bits N F) r (fun _ _ ↦ 0) := by
  intro z k hk upper
  obtain ⟨H,valid⟩ := ok z k hk upper
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let pool := {t | Suitable (F z k) H t ∧ Filtered.possible (q z) k t = true}
    refine ⟨pool,Suitable.buckets (D := H) (fun _ mem ↦ mem.1) (fun _ mem ↦ mem.2),le_of_eq ?_⟩
    let μ := draws (S z) (m z) (q z) (h z)
    let ν := law μ (uniform (bits z))
    have first : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
    rw [measureReal_def]
    refine (congrArg ENNReal.toReal (measure_eq_zero_iff_ae_notMem.mpr ?_)).trans
      ENNReal.toReal_zero
    refine (first.quasiMeasurePreserving.ae valid).mono ?_
    rintro ⟨x,y⟩ good miss
    exact miss (fun b win yes ↦ ⟨regular (stable z k hk) (tiny z) good u y b win yes,yes⟩)
  · rw [mean_const ((J z).nonempty (bits z))]

theorem adequate (pm : PolyBound m) (pq : PolyBound q)
    (V : Codes F) (fast : Fast V) (stable : Steady F)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (tiny : ∀ z, Tiny (J z)) (ok : Almost F hh K e S f A r) :
    Filtered.Adequate (base bits N pm pq V fast) J hh K e S f A :=
  Filtered.Classes.adequate (programs bits N V) pm pq (fast.width.add (PolyBound.const 1))
    fast.width (ready bits N pq fast) lim Learning.Teach.no_exceptions (ok.support stable tiny)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.ClockRows.Names
