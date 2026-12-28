module

public import Proofs.BeeKEM.Security.PhaseTrafficCheckpointProgram

@[expose] public section

namespace Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints

open ClockRows
open ClockRows.Names (label Stable Codes Fast Steady)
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

variable {r z k : Nat} {F : Names.Fields m q W}

def AtDraw (F : Names.Fields m q W) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (z k : Nat)
    (H : Fin (r+2) → Template (m z) (q z) (W z))
    (x : Draw (P z) (m z) (q z) (h z)) : Prop :=
  ∀ y, let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
       let t := Public.visible
        ((D.derived (f z)).game.run (A z (Derived.tags x)) k (fun _ ↦ false) (x,y))
       Game.Accept k true t → Checked (F z k) H t

variable {H : Fin (r+2) → Template (m z) (q z) (W z)}
    {x : Draw (P z) (m z) (q z) (h z)}

theorem regular (stable : Stable (F z k))
    (tiny : Tiny (J z)) (ok : AtDraw F hh K e f A z k H x)
    (u : Learning.Seeds bits q N z) (y : Nat → Bits (bits z)) (b : Bool) :
    let v := outputs J hh K e f A z k u (x,y) b
    Game.Accept k true v → Regular (F z k) H k v := by
  intro v win
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let B := A z (Derived.tags x)
  let input := ticket (bits z) (N z) (q z+1) u
  let j := input.1
  let p := truncate (((J z).ord j).trans ((J z).le j)) input.2
  have part := game_capture D (f z) B k p b ((J z).ord j) (x,y)
  let w := switch (boundary ((J z).left j) ((J z).right j) b)
  obtain ⟨a,eq⟩ := Residual.realized D (f z) (fun _ ↦ B) k x (attach p (x,y)).2 w
  have good : Game.Accept k true (Public.visible ((D.derived (f z)).game.run B k
      (fun _ ↦ false) (x,a))) → Checked (F z k) H (Public.visible ((D.derived (f z)).game.run B k
      (fun _ ↦ false) (x,a))) := ok a
  rw [← eq] at good
  have scored := part.score.mp win
  have actual := (Truth.derived D (f z) B k w (attach p (x,y))).log
  exact ((good scored).suitable actual scored.1).projected stable part (tiny j)

theorem from_cap
    (lim : Game.QueryBound (A z (Derived.tags x)) (q z+1))
    (ok : AtDraw F hh K e f A z (cap (q z+1) k) H x) :
    Filtered.Selective.Protected (generate (m z) (q z) (h z) (hh z) (K z) (e z))
      (f z) (A z (Derived.tags x)) (q z) k (Common.all (m z)) x := by
  intro i _ y t score
  let D := generate (m z) (q z) (h z) (hh z) (K z) (e z)
  let B := A z (Derived.tags x)
  let j := cap (q z+1) k
  obtain ⟨a,eq⟩ := Residual.realized D (f z) (fun _ ↦ B) k x y (switch i)
  have exactRun : t = Public.visible ((D.derived (f z)).game.run B j (fun _ ↦ false) (x,a)) :=
    eq.trans (congrArg Public.visible (run_cap D (f z) k (x,a) (fun _ ↦ false) lim))
  have len : t.log.length ≤ q z+1 := lim.length _ _ _ _
  have many := (accept_cap k true len).mp score
  rw [exactRun] at many
  have check : Checked (F z j) H t := exactRun.symm ▸ ok a many
  exact (check.suitable (Truth.derived D (f z) B k (switch i) (x,y)).log score.1).clear

open MeasureTheory
open Lottery.Retry (mean_const)
variable [∀ z, MeasurableSpace (P z).PK] [∀ z, MeasurableSpace (P z).SK]
    [∀ z, MeasurableSpace (P z).DK] [∀ z, MeasurableSpace (P z).Coins]
    {S : ∀ z, Sources (P z) Unit}

def Sessions (F : Names.Fields m q W) (hh : ∀ z, 0 < h z)
    (K : ∀ z, Keys (P z)) (e : ∀ z, (P z).SK ↪ Bits (bits z))
    (S : ∀ z, Sources (P z) Unit)
    (f : ∀ z, Transform (Draw (P z) (m z) (q z) (h z)) (bits z))
    (A : Derived.Actors P bits m q) (r : Nat) :=
  ∀ z k, 1 ≤ k → k ≤ q z+2 → ∃ H : Fin (r+2) → Template (m z) (q z) (W z),
    ∀ᵐ x ∂draws (S z) (m z) (q z) (h z), AtDraw F hh K e f A z k H x

theorem Sessions.covered (ok : Sessions F hh K e S f A r)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1)) (J : Cuts q N) :
    Filtered.Selective.Covered J hh K e S f A (fun z _ _ _ ↦ Common.all (m z)) := by
  apply Filtered.Selective.Covered.of_protected
  intro z k hk _
  obtain ⟨H,good⟩ := ok z (cap (q z+1) k) (by unfold cap; omega) (cap_le _ _)
  exact good.mono fun x ok ↦ from_cap (lim z (Derived.tags x)) ok

theorem Sessions.support (ok : Sessions F hh K e S f A r)
    (stable : Steady F) (tiny : ∀ z, Tiny (J z)) :
    Filtered.Classes.Supported J hh K e S f A (rules bits N F) r (fun _ _ ↦ 0) := by
  intro z k hk upper
  obtain ⟨H,valid⟩ := ok z k hk upper
  refine ⟨fun _ ↦ 0,?_,?_⟩
  · intro u
    let pool := {t | Regular (F z k) H k t}
    refine ⟨pool,buckets (H := H) (fun _ mem ↦ mem),le_of_eq ?_⟩
    let μ := draws (S z) (m z) (q z) (h z)
    let ν := law μ (uniform (bits z))
    have first : MeasurePreserving Prod.fst ν μ := measurePreserving_fst
    rw [measureReal_def]
    refine (congrArg ENNReal.toReal (measure_eq_zero_iff_ae_notMem.mpr ?_)).trans
      ENNReal.toReal_zero
    refine (first.quasiMeasurePreserving.ae valid).mono ?_
    rintro ⟨x,y⟩ good miss
    exact miss (fun b win _ ↦ regular (stable z k hk) (tiny z) good u y b win)
  · rw [mean_const ((J z).nonempty (bits z))]

theorem adequate (pm : PolyBound m) (pq : PolyBound q)
    (V : Codes F) (fast : Fast V) (stable : Steady F)
    (lim : ∀ z a, Game.QueryBound (A z a) (q z+1))
    (tiny : ∀ z, Tiny (J z)) (ok : Sessions F hh K e S f A r) :
    Filtered.Adequate (base bits N pm pq V fast) J hh K e S f A :=
  Filtered.Classes.adequate (programs bits N V) pm pq (pq.add (PolyBound.const 2))
    fast.width (ready bits N pq fast) lim Learning.Teach.no_exceptions (ok.support stable tiny)

end Proofs.BeeKEM.Security.Live.Phase.Traffic.Checkpoints
